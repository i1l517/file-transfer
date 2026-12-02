'use strict';
// 폰 <-> PC 고속 파일 전송 서버 (의존성 없음, Node 18.15+)
// 사용법: node server.js [저장할 폴더] [--send=보낼 폴더] [--no-open]

const http = require('http');
const https = require('https');
const fs = require('fs');
const fsp = fs.promises;
const path = require('path');
const os = require('os');
const crypto = require('crypto');
const { pipeline } = require('stream');
const zlib = require('zlib');
const { exec, execFile } = require('child_process');

const args = process.argv.slice(2);
const NO_OPEN = args.includes('--no-open');
const destArg = args.find(a => !a.startsWith('--'));
const DEST = path.resolve(destArg || path.join(__dirname, 'received'));
const sendArg = args.find(a => a.startsWith('--send='));
// PC -> 폰: 이 폴더에 넣은 파일이 폰 화면의 "받기" 탭에 나타난다
const OUTBOX = path.resolve(sendArg ? sendArg.slice(7) : process.env.SEND_DIR || path.join(__dirname, 'send'));
const START_PORT = Number(process.env.PORT) || 8080;             // HTTP: PC 안내 화면 + 예비 주소
const START_HTTPS_PORT = Number(process.env.HTTPS_PORT) || 8443; // HTTPS: 폰이 접속하는 기본 주소
let HTTP_PORT = 0, HTTPS_PORT = 0;                               // 실제로 열린 포트
const PART = '.xfer-part'; // 전송 중인 파일의 임시 확장자
const TOKEN = loadToken();

const stats = { files: 0, bytes: 0, active: 0, last: '', sentFiles: 0, sentBytes: 0, lastSent: '' };
const active = new Map(); // part 경로 -> { req, done }
const madeDirs = new Set();

fs.mkdirSync(DEST, { recursive: true });
fs.mkdirSync(OUTBOX, { recursive: true });
const OUTBOX_REAL = fs.realpathSync(OUTBOX);

// ---------- helpers ----------

function loadToken() {
  const f = path.join(__dirname, '.token');
  try {
    const t = fs.readFileSync(f, 'utf8').trim();
    if (/^[a-z0-9]{6}$/.test(t)) return t;
  } catch {}
  const t = crypto.randomBytes(8).toString('hex').slice(0, 6);
  try { fs.writeFileSync(f, t); } catch {}
  return t;
}

// USB 테더링 어댑터 판별: Windows 어댑터 설명(예: "SAMSUNG Mobile USB Remote NDIS Network Device")으로 구분.
// 자동 감지가 안 되는 기기는 환경변수 USB_ADAPTER_MATCH 에 설명 일부를 넣어 지정할 수 있다.
const USB_RE = /remote ndis|rndis|usb ?ncm|ncm host|cdc[ -]?(ncm|ecm)|internet sharing|android|samsung mobile usb|apple mobile device ethernet/i;
const USB_EXTRA = process.env.USB_ADAPTER_MATCH ? process.env.USB_ADAPTER_MATCH.toLowerCase() : null;
const VIRT_RE = /nord|vpn|tap|tun|vethernet|virtual|wsl|docker|vmware|hyper-v|loopback|bluetooth/i;
let adapterDesc = new Map(); // mac (aa:bb:..) -> 어댑터 설명

function queryAdapters() {
  return new Promise(resolve => {
    if (process.platform !== 'win32') return resolve();
    execFile('powershell.exe', ['-NoProfile', '-NonInteractive', '-Command',
      "Get-NetAdapter | ForEach-Object { $_.MacAddress + '|' + $_.InterfaceDescription }"],
      { windowsHide: true, timeout: 15000 }, (err, stdout) => {
        if (!err) {
          const m = new Map();
          for (const line of String(stdout).split(/\r?\n/)) {
            const k = line.indexOf('|');
            if (k > 0) m.set(line.slice(0, k).trim().toLowerCase().replace(/-/g, ':'), line.slice(k + 1).trim());
          }
          adapterDesc = m;
        }
        resolve();
      });
  });
}

function isUsbTether(desc, address) {
  if (!desc) return address.startsWith('192.168.42.'); // 설명을 못 얻었을 때: 안드로이드 기본 USB 테더링 대역
  return USB_RE.test(desc) || (USB_EXTRA !== null && desc.toLowerCase().includes(USB_EXTRA));
}

function lanAddresses() {
  const out = [];
  for (const [name, list] of Object.entries(os.networkInterfaces())) {
    for (const a of list || []) {
      if (a.family !== 'IPv4' || a.internal || a.address.startsWith('169.254.')) continue;
      const desc = adapterDesc.get(a.mac) || '';
      const usb = isUsbTether(desc, a.address);
      const virtual = !usb && VIRT_RE.test(name + ' ' + desc);
      out.push({ name, address: a.address, usb, virtual, label: usb ? 'USB 테더링' : name });
    }
  }
  const rank = a => (a.usb ? 0 : a.virtual ? 2 : 1);
  return out.sort((a, b) => rank(a) - rank(b));
}

function addrList() {
  return lanAddresses().map(a => ({
    ...a,
    url: `https://${a.address}:${HTTPS_PORT}/${TOKEN}/`,
    httpUrl: `http://${a.address}:${HTTP_PORT}/${TOKEN}/`,
  }));
}

// ---------- HTTPS 인증서 (자체 서명) ----------
// 브라우저는 HTTPS 페이지에서만 "화면 켜짐 유지"를 허용하므로, 서버가 직접 인증서를 만들어 HTTPS 로 연다.
// 외부 프로그램 없이 X.509 인증서를 DER 로 직접 조립한다.

function der(tag, ...parts) {
  const body = Buffer.concat(parts);
  let len;
  if (body.length < 128) len = Buffer.from([body.length]);
  else {
    const b = [];
    for (let n = body.length; n > 0; n = Math.floor(n / 256)) b.unshift(n % 256);
    len = Buffer.from([0x80 | b.length, ...b]);
  }
  return Buffer.concat([Buffer.from([tag]), len, body]);
}
const derSeq = (...p) => der(0x30, ...p);
function derOid(dotted) {
  const a = dotted.split('.').map(Number);
  const out = [a[0] * 40 + a[1]];
  for (const v of a.slice(2)) {
    const st = [v & 127];
    for (let n = v >> 7; n > 0; n >>= 7) st.unshift((n & 127) | 128);
    out.push(...st);
  }
  return der(0x06, Buffer.from(out));
}
const derTime = d => der(0x17, Buffer.from(d.toISOString().replace(/[-:T]/g, '').slice(2, 14) + 'Z'));
const toPem = (label, buf) =>
  `-----BEGIN ${label}-----\n${buf.toString('base64').match(/.{1,64}/g).join('\n')}\n-----END ${label}-----\n`;

function makeSelfSignedCert() {
  const { publicKey, privateKey } = crypto.generateKeyPairSync('ec', { namedCurve: 'prime256v1' });
  const sigAlg = derSeq(derOid('1.2.840.10045.4.3.2')); // ecdsa-with-SHA256
  const name = derSeq(der(0x31, derSeq(derOid('2.5.4.3'), der(0x0c, Buffer.from('Phone Transfer (this PC)')))));
  const serial = crypto.randomBytes(8);
  serial[0] = (serial[0] & 0x7f) | 0x40;
  const now = Date.now();
  const sans = [der(0x82, Buffer.from('localhost')), der(0x87, Buffer.from([127, 0, 0, 1]))];
  for (const a of lanAddresses()) sans.push(der(0x87, Buffer.from(a.address.split('.').map(Number))));
  const extensions = der(0xa3, derSeq(
    derSeq(derOid('2.5.29.17'), der(0x04, derSeq(...sans))),                              // subjectAltName
    derSeq(derOid('2.5.29.19'), der(0x01, Buffer.from([0xff])), der(0x04, derSeq())),     // basicConstraints: CA 아님
    derSeq(derOid('2.5.29.37'), der(0x04, derSeq(derOid('1.3.6.1.5.5.7.3.1')))),          // 용도: 서버 인증
  ));
  const tbs = derSeq(
    der(0xa0, der(0x02, Buffer.from([2]))),                                               // v3
    der(0x02, serial), sigAlg, name,
    derSeq(derTime(new Date(now - 864e5)), derTime(new Date(now + 730 * 864e5))),
    name, publicKey.export({ type: 'spki', format: 'der' }), extensions,
  );
  const sig = crypto.sign('sha256', tbs, privateKey);
  return {
    key: privateKey.export({ type: 'pkcs8', format: 'pem' }),
    cert: toPem('CERTIFICATE', derSeq(tbs, sigAlg, der(0x03, Buffer.from([0]), sig))),
  };
}

// 인증서는 한 번 만들어 저장해 두고 다시 쓴다 (바뀌면 폰에서 경고를 또 넘겨야 하므로)
function loadCert() {
  const kf = path.join(__dirname, 'key.pem'), cf = path.join(__dirname, 'cert.pem');
  try {
    const key = fs.readFileSync(kf, 'utf8'), cert = fs.readFileSync(cf, 'utf8');
    const x = new crypto.X509Certificate(cert);
    if (new Date(x.validTo).getTime() - Date.now() > 30 * 864e5 &&
        x.checkPrivateKey(crypto.createPrivateKey(key))) return { key, cert };
  } catch {}
  const made = makeSelfSignedCert();
  try { fs.writeFileSync(kf, made.key); fs.writeFileSync(cf, made.cert); } catch {}
  return made;
}

// 어댑터 구성이 바뀌었는지 비교하기 위한 서명 (USB 케이블을 나중에 꽂는 경우 대비)
function ifaceSignature() {
  const s = [];
  for (const [name, list] of Object.entries(os.networkInterfaces())) {
    for (const a of list || []) {
      if (a.family === 'IPv4' && !a.internal && !a.address.startsWith('169.254.')) s.push(name + '=' + a.address);
    }
  }
  return s.sort().join(',');
}

function isLoopback(addr) {
  return addr === '127.0.0.1' || addr === '::1' || addr === '::ffff:127.0.0.1';
}

function fmtBytes(n) {
  const u = ['B', 'KB', 'MB', 'GB', 'TB'];
  let i = 0;
  while (n >= 1024 && i < u.length - 1) { n /= 1024; i++; }
  return (i === 0 ? n : n.toFixed(n < 10 ? 2 : 1)) + ' ' + u[i];
}

function sendJson(res, code, obj) {
  const body = JSON.stringify(obj);
  res.writeHead(code, {
    'Content-Type': 'application/json; charset=utf-8',
    'Content-Length': Buffer.byteLength(body),
    'Cache-Control': 'no-store',
  });
  res.end(body);
}

function sendText(res, code, text, type = 'text/plain') {
  res.writeHead(code, { 'Content-Type': type + '; charset=utf-8', 'Cache-Control': 'no-store' });
  res.end(text);
}

function readBody(req, limit) {
  return new Promise((resolve, reject) => {
    const chunks = [];
    let len = 0;
    req.on('data', c => {
      len += c.length;
      if (len > limit) { reject(new Error('body too large')); req.destroy(); return; }
      chunks.push(c);
    });
    req.on('end', () => resolve(Buffer.concat(chunks).toString('utf8')));
    req.on('error', reject);
  });
}

const sleep = ms => new Promise(r => setTimeout(r, ms));

const RESERVED = /^(con|prn|aux|nul|com[1-9]|lpt[1-9])(\..*)?$/i;

// 폰에서 온 상대 경로를 DEST 안의 안전한 Windows 경로로 변환. 잘못된 경로면 null.
function resolveSafe(rel) {
  if (typeof rel !== 'string' || !rel || rel.length > 4096) return null;
  const segs = rel.split(/[\\/]+/).filter(s => s && s !== '.');
  if (!segs.length) return null;
  const out = [];
  for (let seg of segs) {
    if (seg === '..') return null;
    seg = seg.replace(/[<>:"|?*\x00-\x1f]/g, '_').replace(/[. ]+$/, m => '_'.repeat(m.length));
    if (!seg) seg = '_';
    if (RESERVED.test(seg)) seg = '_' + seg;
    out.push(seg);
  }
  const full = path.join(DEST, ...out);
  if (!full.startsWith(DEST.endsWith(path.sep) ? DEST : DEST + path.sep)) return null;
  return full;
}

async function freeSpace() {
  try {
    const s = await fsp.statfs(DEST);
    return s.bavail * s.bsize;
  } catch { return null; }
}

// 백신 등이 방금 쓴 파일을 잠깐 잡고 있을 수 있어서 rename 은 몇 번 재시도
async function renameRetry(from, to) {
  for (let i = 0; ; i++) {
    try { return await fsp.rename(from, to); }
    catch (e) {
      if (i >= 8 || !['EPERM', 'EBUSY', 'EACCES'].includes(e.code)) throw e;
      await sleep(40 * (i + 1));
    }
  }
}

// ---------- API ----------

// 반환값: -1 이미 완료, -2 잘못된 경로, 0 이상 = 이어받을 위치(바이트)
async function checkOne(entry) {
  if (!Array.isArray(entry)) return -2;
  const full = resolveSafe(entry[0]);
  const size = entry[1];
  if (!full || !Number.isSafeInteger(size) || size < 0) return -2;
  const st = await fsp.stat(full).catch(() => null);
  if (st && st.isFile() && st.size === size) return -1;
  const ps = await fsp.stat(full + PART).catch(() => null);
  if (ps && ps.isFile() && ps.size <= size) return ps.size;
  return 0;
}

async function handleCheck(req, res) {
  let body;
  try { body = JSON.parse(await readBody(req, 64 << 20)); }
  catch { return sendJson(res, 400, { error: 'bad json' }); }
  const files = body && body.files;
  if (!Array.isArray(files)) return sendJson(res, 400, { error: 'bad request' });
  const r = new Array(files.length);
  let i = 0;
  await Promise.all(Array.from({ length: 32 }, async () => {
    while (i < files.length) { const k = i++; r[k] = await checkOne(files[k]); }
  }));
  sendJson(res, 200, { r });
}

async function handlePut(req, res, q) {
  const rel = q.get('p');
  const full = resolveSafe(rel);
  const size = Number(q.get('s'));
  const offset = Number(q.get('o') || 0);
  const mtime = Number(q.get('m') || 0);
  if (!full || !Number.isSafeInteger(size) || size < 0 ||
      !Number.isSafeInteger(offset) || offset < 0 || offset > size) {
    return sendJson(res, 400, { error: 'bad request' });
  }
  const part = full + PART;

  // 같은 파일에 대한 이전 전송이 아직 걸려 있으면 끊고 정리될 때까지 대기
  const prev = active.get(part);
  if (prev) { prev.req.destroy(); await prev.done; }

  let release;
  const done = new Promise(r => { release = r; });
  active.set(part, { req, done });
  stats.active++;
  const finish = () => {
    if (active.get(part) && active.get(part).req === req) active.delete(part);
    stats.active--;
    release();
  };

  let flags = 'w';
  try {
    const dir = path.dirname(full);
    if (!madeDirs.has(dir)) { await fsp.mkdir(dir, { recursive: true }); madeDirs.add(dir); }
    if (offset > 0) {
      const ps = await fsp.stat(part).catch(() => null);
      if (!ps || ps.size < offset) {
        finish();
        return sendJson(res, 409, { error: 'offset mismatch', have: ps ? ps.size : 0 });
      }
      flags = 'r+';
    }
  } catch (e) {
    finish();
    return sendJson(res, 500, { error: e.code || e.message });
  }

  const ws = fs.createWriteStream(part, { flags, start: offset, highWaterMark: 4 << 20 });
  pipeline(req, ws, async err => {
    try {
      if (err) throw err;
      const got = offset + ws.bytesWritten;
      if (got !== size) {
        if (got > size) await fsp.rm(part, { force: true });
        return sendJson(res, 400, { error: 'size mismatch', have: got });
      }
      if (flags === 'r+') await fsp.truncate(part, size);
      await renameRetry(part, full);
      if (mtime > 0) await fsp.utimes(full, new Date(), new Date(mtime)).catch(() => {});
      stats.files++;
      stats.last = rel;
      sendJson(res, 200, { ok: true });
    } catch (e) {
      if (!res.headersSent && !res.destroyed) sendJson(res, 500, { error: e.code || e.message });
    } finally {
      finish();
    }
  });
  req.on('data', c => { stats.bytes += c.length; });
}

// ---------- PC -> 폰 (보낼 폴더) ----------

// 폰에서 온 상대 경로를 base 안의 실제 경로로. 이름을 바꾸지 않고, 이상한 경로면 null.
function resolveIn(base, rel) {
  if (typeof rel !== 'string' || rel.length > 4096) return null;
  const segs = rel.split(/[\\/]+/).filter(s => s && s !== '.');
  if (segs.some(s => s === '..' || /[<>:"|?*\x00-\x1f]/.test(s))) return null;
  return path.join(base, ...segs);
}

// 바로가기/정션으로 보낼 폴더 밖을 가리키는 경우를 막기 위해 실제 경로로 확인
async function outboxStat(full) {
  try {
    const real = await fsp.realpath(full);
    const root = OUTBOX_REAL.endsWith(path.sep) ? OUTBOX_REAL : OUTBOX_REAL + path.sep;
    if (real !== OUTBOX_REAL && !real.startsWith(root)) return null;
    return await fsp.stat(real);
  } catch { return null; }
}

const SKIP_NAMES = /^(desktop\.ini|thumbs\.db|\.ds_store)$/i;
const LIST_LIMIT = 200000;

// base 아래의 모든 파일 (바로가기/정션은 따라가지 않음). p 는 '/' 로 구분한 상대 경로.
async function walk(base) {
  const out = [];
  async function rec(dir, rel) {
    let ents;
    try { ents = await fsp.readdir(dir, { withFileTypes: true }); } catch { return; }
    ents.sort((a, b) => a.name.localeCompare(b.name, 'ko', { numeric: true }));
    const files = ents.filter(e => e.isFile() && !SKIP_NAMES.test(e.name) && !e.name.endsWith(PART));
    const sts = await Promise.all(files.map(e => fsp.stat(path.join(dir, e.name)).catch(() => null)));
    files.forEach((e, k) => {
      if (sts[k] && out.length < LIST_LIMIT) {
        out.push({ p: rel ? rel + '/' + e.name : e.name, s: sts[k].size, m: Math.floor(sts[k].mtimeMs), full: path.join(dir, e.name) });
      }
    });
    for (const e of ents) {
      if (out.length >= LIST_LIMIT) return;
      if (e.isDirectory()) await rec(path.join(dir, e.name), rel ? rel + '/' + e.name : e.name);
    }
  }
  await rec(base, '');
  return out;
}

// PC 안내 화면용 요약 (1초마다 물어보므로 3초 동안 재사용)
let outSum = { files: 0, bytes: 0, at: 0 }, outSumBusy = null;
function outboxSummary() {
  if (Date.now() - outSum.at > 3000 && !outSumBusy) {
    outSumBusy = walk(OUTBOX).then(l => {
      outSum = { files: l.length, bytes: l.reduce((a, f) => a + f.s, 0), at: Date.now() };
    }).catch(() => {}).finally(() => { outSumBusy = null; });
  }
  return outSum;
}

function disposition(name) {
  const ascii = name.replace(/[^\x20-\x7e]|["\\%]/g, '_');
  const enc = encodeURIComponent(name).replace(/['()*]/g, c => '%' + c.charCodeAt(0).toString(16).toUpperCase());
  return `attachment; filename="${ascii}"; filename*=UTF-8''${enc}`;
}

// 폰 화면에 다운로드 진행률을 보여 주기 위한 기록. 폰 페이지가 링크마다 붙인 id 로 구분한다.
// 브라우저가 끊긴 다운로드를 이어받으면 같은 id 로 새 요청이 오고, 그 요청이 기록을 대신한다.
// files/filesDone: zip 이면 안에 든 파일 수와 다 보낸 파일 수 (폰 화면의 "파일 3 / 120" 표시용)
const downloads = new Map(); // id -> { name, total, sent, state: 'active'|'done'|'fail', files, filesDone, at }
const DL_ID = /^[a-z0-9]{6,32}$/;

function trackDownload(id, name, total, start, files = 1) {
  if (!id || !DL_ID.test(id)) return { add() {}, fileDone() {}, end() {} };
  const now = Date.now();
  for (const [k, v] of downloads) if (now - v.at > 6 * 3600e3) downloads.delete(k);
  const d = { name, total, sent: start, state: 'active', files, filesDone: 0, at: now };
  downloads.set(id, d);
  return {
    add(n) { d.sent += n; d.at = Date.now(); },
    fileDone() { d.filesDone++; },
    end(ok) {
      if (d.state !== 'active') return;
      d.state = ok ? 'done' : 'fail'; d.at = Date.now();
      if (ok) d.filesDone = d.files;
    },
  };
}

function handleProgress(req, res, q) {
  const r = {};
  for (const id of String(q.get('ids') || '').split(',').slice(0, 200)) {
    const d = downloads.get(id);
    if (d) r[id] = [d.total, d.sent, d.state, d.files, d.filesDone];
  }
  sendJson(res, 200, { r });
}

async function handleList(req, res) {
  const files = await walk(OUTBOX);
  sendJson(res, 200, { dir: OUTBOX, truncated: files.length >= LIST_LIMIT, files: files.map(f => [f.p, f.s, f.m]) });
}

// 파일 하나 내려받기. Range 를 지원해서 폰 브라우저가 끊긴 다운로드를 이어받을 수 있다.
async function handleGet(req, res, q) {
  const rel = q.get('p') || '';
  const full = resolveIn(OUTBOX, rel);
  const st = full && full !== OUTBOX && await outboxStat(full);
  if (!st || !st.isFile()) return sendJson(res, 404, { error: 'not found' });
  const size = st.size;
  const etag = `"${size.toString(36)}-${Math.floor(st.mtimeMs).toString(36)}"`;
  const lastMod = st.mtime.toUTCString();
  const headers = {
    'Content-Type': 'application/octet-stream',
    'Content-Disposition': disposition(path.basename(full)),
    'Accept-Ranges': 'bytes', 'ETag': etag, 'Last-Modified': lastMod, 'Cache-Control': 'no-store',
  };
  let start = 0, end = size - 1, code = 200;
  const range = req.headers.range, ifRange = req.headers['if-range'];
  if (range && size > 0 && (!ifRange || ifRange === etag || ifRange === lastMod)) {
    const m = /^bytes=(\d*)-(\d*)$/.exec(range.trim());
    if (m && (m[1] || m[2])) {
      if (m[1]) { start = Number(m[1]); if (m[2]) end = Math.min(Number(m[2]), size - 1); }
      else start = Math.max(0, size - Number(m[2]));
      if (start >= size || start > end) {
        res.writeHead(416, { 'Content-Range': `bytes */${size}` });
        return res.end();
      }
      code = 206;
      headers['Content-Range'] = `bytes ${start}-${end}/${size}`;
    }
  }
  headers['Content-Length'] = size ? end - start + 1 : 0;
  res.writeHead(code, headers);
  if (req.method === 'HEAD') return res.end();
  const dl = trackDownload(q.get('id'), path.basename(full), size, start);
  if (size === 0) { stats.sentFiles++; stats.lastSent = rel; dl.end(true); return res.end(); }
  const rs = fs.createReadStream(full, { start, end, highWaterMark: 4 << 20 });
  rs.on('data', c => { stats.sentBytes += c.length; dl.add(c.length); });
  pipeline(rs, res, err => {
    if (!err && end === size - 1) { stats.sentFiles++; stats.lastSent = rel; }
    dl.end(!err);
  });
}

// ---- zip: 압축 없이 묶기만 한다 (PC 부담이 적고, 크기를 미리 알 수 있어 폰에 진행률이 표시됨) ----

const U32 = 0xffffffff;
let CRC_T = null;
function crc32(buf, crc) {
  if (zlib.crc32) return zlib.crc32(buf, crc);
  if (!CRC_T) {
    CRC_T = new Int32Array(256);
    for (let n = 0; n < 256; n++) { let c = n; for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1; CRC_T[n] = c; }
  }
  let c = ~crc;
  for (let i = 0; i < buf.length; i++) c = CRC_T[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return ~c >>> 0;
}

function dosDateTime(ms) {
  const d = new Date(ms || Date.now());
  const y = Math.min(d.getFullYear(), 2107);
  if (y < 1980) return [0, 33];
  return [(d.getHours() << 11) | (d.getMinutes() << 5) | (d.getSeconds() >> 1),
          ((y - 1980) << 9) | ((d.getMonth() + 1) << 5) | d.getDate()];
}

const cdExtraLen = e => (e.big || e.offBig) ? 4 + (e.big ? 16 : 0) + (e.offBig ? 8 : 0) : 0;

// 파일 크기만으로 zip 전체 배치를 미리 계산 (ZIP64 는 4GB 를 넘는 부분에만 쓴다)
function planZip(files) {
  let off = 0;
  const entries = files.map(f => {
    const nameBuf = Buffer.from(f.name, 'utf8');
    const big = f.s >= U32;
    const e = { ...f, nameBuf, big, off, offBig: off >= U32, crc: 0 };
    off += 30 + nameBuf.length + (big ? 20 : 0) + f.s + (big ? 24 : 16);
    return e;
  });
  const cdStart = off;
  let cdSize = 0;
  for (const e of entries) cdSize += 46 + e.nameBuf.length + cdExtraLen(e);
  const need64 = entries.length >= 0xffff || cdStart >= U32 || cdSize >= U32;
  return { entries, cdStart, cdSize, need64, total: cdStart + cdSize + (need64 ? 76 : 0) + 22 };
}

function localHeader(e) {
  const [t, d] = dosDateTime(e.m);
  const ex = e.big ? 20 : 0, n = e.nameBuf.length;
  const b = Buffer.alloc(30 + n + ex);
  b.writeUInt32LE(0x04034b50, 0);
  b.writeUInt16LE(e.big ? 45 : 20, 4);
  b.writeUInt16LE(0x0808, 6);            // 크기/CRC 는 파일 뒤(data descriptor)에, 이름은 UTF-8
  b.writeUInt16LE(t, 10); b.writeUInt16LE(d, 12);
  if (e.big) { b.writeUInt32LE(U32, 18); b.writeUInt32LE(U32, 22); }
  b.writeUInt16LE(n, 26); b.writeUInt16LE(ex, 28);
  e.nameBuf.copy(b, 30);
  if (e.big) { b.writeUInt16LE(1, 30 + n); b.writeUInt16LE(16, 32 + n); }
  return b;
}

function dataDescriptor(e) {
  const b = Buffer.alloc(e.big ? 24 : 16);
  b.writeUInt32LE(0x08074b50, 0); b.writeUInt32LE(e.crc, 4);
  if (e.big) { b.writeBigUInt64LE(BigInt(e.s), 8); b.writeBigUInt64LE(BigInt(e.s), 16); }
  else { b.writeUInt32LE(e.s, 8); b.writeUInt32LE(e.s, 12); }
  return b;
}

function centralHeader(e) {
  const [t, d] = dosDateTime(e.m);
  const ex = cdExtraLen(e), n = e.nameBuf.length;
  const b = Buffer.alloc(46 + n + ex);
  b.writeUInt32LE(0x02014b50, 0);
  b.writeUInt16LE(45, 4);
  b.writeUInt16LE(ex ? 45 : 20, 6);
  b.writeUInt16LE(0x0808, 8);
  b.writeUInt16LE(t, 12); b.writeUInt16LE(d, 14);
  b.writeUInt32LE(e.crc, 16);
  b.writeUInt32LE(e.big ? U32 : e.s, 20); b.writeUInt32LE(e.big ? U32 : e.s, 24);
  b.writeUInt16LE(n, 28); b.writeUInt16LE(ex, 30);
  b.writeUInt32LE(e.offBig ? U32 : e.off, 42);
  e.nameBuf.copy(b, 46);
  if (ex) {
    let o = 46 + n;
    b.writeUInt16LE(1, o); b.writeUInt16LE(ex - 4, o + 2); o += 4;
    if (e.big) { b.writeBigUInt64LE(BigInt(e.s), o); b.writeBigUInt64LE(BigInt(e.s), o + 8); o += 16; }
    if (e.offBig) b.writeBigUInt64LE(BigInt(e.off), o);
  }
  return b;
}

function endRecords(plan) {
  const n = plan.entries.length, parts = [];
  if (plan.need64) {
    const z = Buffer.alloc(56);
    z.writeUInt32LE(0x06064b50, 0); z.writeBigUInt64LE(44n, 4);
    z.writeUInt16LE(45, 12); z.writeUInt16LE(45, 14);
    z.writeBigUInt64LE(BigInt(n), 24); z.writeBigUInt64LE(BigInt(n), 32);
    z.writeBigUInt64LE(BigInt(plan.cdSize), 40); z.writeBigUInt64LE(BigInt(plan.cdStart), 48);
    const l = Buffer.alloc(20);
    l.writeUInt32LE(0x07064b50, 0);
    l.writeBigUInt64LE(BigInt(plan.cdStart + plan.cdSize), 8); l.writeUInt32LE(1, 16);
    parts.push(z, l);
  }
  const e = Buffer.alloc(22);
  e.writeUInt32LE(0x06054b50, 0);
  e.writeUInt16LE(Math.min(n, 0xffff), 8); e.writeUInt16LE(Math.min(n, 0xffff), 10);
  e.writeUInt32LE(Math.min(plan.cdSize, U32), 12); e.writeUInt32LE(Math.min(plan.cdStart, U32), 16);
  parts.push(e);
  return Buffer.concat(parts);
}

function writeOut(res, buf) {
  if (res.destroyed) return Promise.reject(new Error('연결 끊김'));
  if (res.write(buf)) return Promise.resolve();
  return new Promise((ok, bad) => {
    const done = () => { res.off('drain', onDrain); res.off('close', onClose); };
    const onDrain = () => { done(); ok(); };
    const onClose = () => { done(); bad(new Error('연결 끊김')); };
    res.once('drain', onDrain); res.once('close', onClose);
  });
}

// 폴더를 zip 하나로 내려받기 (p 가 비어 있으면 보낼 폴더 전체)
async function handleZip(req, res, q) {
  const dir = resolveIn(OUTBOX, q.get('p') || '');
  const st = dir && await outboxStat(dir);
  if (!st || !st.isDirectory()) return sendJson(res, 404, { error: 'not found' });
  const files = await walk(dir);
  if (!files.length) return sendJson(res, 404, { error: 'empty' });
  const top = dir === OUTBOX ? '' : path.basename(dir);
  const plan = planZip(files.map(f => ({ ...f, name: top ? top + '/' + f.p : f.p })));
  res.writeHead(200, {
    'Content-Type': 'application/zip',
    'Content-Length': plan.total,
    'Content-Disposition': disposition((top || os.hostname() + '_send') + '.zip'),
    'Cache-Control': 'no-store',
  });
  if (req.method === 'HEAD') return res.end();
  const dl = trackDownload(q.get('id'), (top || os.hostname() + '_send') + '.zip', plan.total, 0, plan.entries.length);
  const out = async b => { await writeOut(res, b); dl.add(b.length); };
  try {
    for (const e of plan.entries) {
      await out(localHeader(e));
      let crc = 0, got = 0;
      if (e.s > 0) {
        for await (const c of fs.createReadStream(e.full, { start: 0, end: e.s - 1, highWaterMark: 4 << 20 })) {
          crc = crc32(c, crc); got += c.length;
          stats.sentBytes += c.length;
          await out(c);
        }
      }
      if (got !== e.s) throw new Error('전송 중에 파일이 바뀜: ' + e.name);
      e.crc = crc;
      await out(dataDescriptor(e));
      dl.fileDone();
      stats.sentFiles++; stats.lastSent = e.name;
    }
    let batch = [], len = 0;
    for (const e of plan.entries) {
      const b = centralHeader(e); batch.push(b); len += b.length;
      if (len > 1 << 20) { await out(Buffer.concat(batch)); batch = []; len = 0; }
    }
    batch.push(endRecords(plan));
    await out(Buffer.concat(batch));
    res.end();
    dl.end(true);
  } catch (err) {
    dl.end(false);
    if (!res.destroyed) { console.error('\n  zip 전송 중단:', err.message); res.destroy(); }
  }
}

// ---------- routing ----------

async function handle(req, res) {
  const url = new URL(req.url, 'http://x');
  const p = url.pathname;
  const local = isLoopback(req.socket.remoteAddress);

  if (p === '/') {
    if (local) return sendText(res, 200, dashboardHtml(), 'text/html');
    return sendText(res, 404, 'PC 화면에 표시된 주소 전체(끝의 코드 포함)로 접속해 주세요.');
  }
  if (p === '/status' && local) {
    return sendJson(res, 200, { ...stats, dest: DEST, free: await freeSpace(), addrs: addrList(), outbox: OUTBOX, out: outboxSummary() });
  }
  if (p === '/open-send' && local && req.method === 'POST') {
    if (process.platform === 'win32') execFile('explorer.exe', [OUTBOX], () => {});
    return sendJson(res, 200, { ok: true });
  }

  const prefix = '/' + TOKEN;
  if (p === prefix) { res.writeHead(302, { Location: prefix + '/' }); return res.end(); }
  if (!p.startsWith(prefix + '/')) return sendText(res, 404, 'Not found');
  const sub = p.slice(prefix.length);

  if (sub === '/' && req.method === 'GET') {
    const html = await fsp.readFile(path.join(__dirname, 'index.html'));
    res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
    return res.end(html);
  }
  if (sub === '/api/info' && req.method === 'GET') {
    // 폰이 어느 어댑터로 들어왔는지 알려 준다 (USB 테더링이면 폰 화면에 표시)
    const localAddr = String(req.socket.localAddress || '').replace(/^::ffff:/, '');
    const via = lanAddresses().find(a => a.address === localAddr);
    return sendJson(res, 200, {
      dest: DEST, free: await freeSpace(), host: os.hostname(),
      via: via ? (via.usb ? 'usb' : 'lan') : 'local',
      httpsPort: HTTPS_PORT,
    });
  }
  if (sub === '/api/check' && req.method === 'POST') return handleCheck(req, res);
  if (sub === '/api/put' && req.method === 'PUT') return handlePut(req, res, url.searchParams);
  const get = req.method === 'GET' || req.method === 'HEAD';
  if (sub === '/api/list' && get) return handleList(req, res);
  if (sub === '/api/get' && get) return handleGet(req, res, url.searchParams);
  if (sub === '/api/zip' && get) return handleZip(req, res, url.searchParams);
  if (sub === '/api/progress' && get) return handleProgress(req, res, url.searchParams);
  sendText(res, 404, 'Not found');
}

function dashboardHtml() {
  const data = JSON.stringify({ addrs: addrList(), dest: DEST }).replace(/</g, '\\u003c');
  return `<!doctype html>
<html lang="ko"><head><meta charset="utf-8"><title>폰 ↔ PC 전송 (PC)</title>
<style>
  body{font-family:"Segoe UI","Malgun Gothic",sans-serif;background:#0f1115;color:#e8eaed;margin:0;display:flex;justify-content:center}
  main{max-width:640px;width:100%;padding:32px 20px}
  h1{font-size:22px;margin:0 0 4px}
  .mut{color:#9aa3b2;font-size:14px}
  .card{background:#191c22;border:1px solid #2a2f3a;border-radius:14px;padding:20px;margin-top:16px}
  #qr{background:#fff;border-radius:10px;padding:6px;display:inline-block;line-height:0}
  #url{font-size:22px;font-weight:600;word-break:break-all;margin:12px 0 4px;font-family:Consolas,monospace}
  .row{display:flex;gap:20px;align-items:center;flex-wrap:wrap}
  button{background:#232833;color:#e8eaed;border:1px solid #2a2f3a;border-radius:8px;padding:6px 10px;margin:4px 6px 0 0;cursor:pointer;font-size:13px}
  button.on{border-color:#5b8dff;color:#5b8dff}
  .big{font-size:28px;font-weight:700}
  ol{margin:8px 0 0;padding-left:20px;line-height:1.7}
  code{background:#232833;padding:1px 6px;border-radius:5px}
  .pill{font-size:12px;border:1px solid #2a2f3a;border-radius:20px;padding:2px 10px;margin-left:6px}
  .pill.on{border-color:#4ade80;color:#4ade80}
  #via{font-size:13px;margin-top:6px;color:#9aa3b2} #via.usb{color:#4ade80;font-weight:600}
</style></head><body><main>
<h1>폰 ↔ PC 전송</h1>
<div class="mut">이 창은 PC용 안내 화면입니다. 전송이 끝날 때까지 서버 창(검은 창)을 닫지 마세요.</div>
<div class="card">
  <div class="row"><div id="qr"></div>
    <div style="flex:1;min-width:240px">
      <div class="mut">폰 카메라로 QR을 찍거나, 폰 브라우저에 아래 주소를 입력하세요</div>
      <div id="url"></div><div id="via"></div><div id="ifs"></div>
    </div></div>
</div>
<div class="card mut">
  <b style="color:#e8eaed">폰에 경고 화면이 뜨면 (처음 한 번만)</b>
  <ol>
    <li>"연결이 비공개로 설정되어 있지 않습니다" 화면에서 <b>고급</b> 누르기</li>
    <li>맨 아래 <b>…(안전하지 않음)(으)로 이동</b> 누르기</li>
  </ol>
  <div style="margin-top:8px">이 PC가 직접 만든 인증서라서 나오는 경고입니다. 파일은 케이블/공유기 안에서 이 PC로만 전송됩니다. HTTPS로 열어야 전송 중에 폰 화면이 꺼지지 않습니다.</div>
  <div style="margin-top:8px"><span id="altLabel"></span> <code id="alt"></code></div>
  <button id="mode"></button>
</div>
<div class="card">
  <div class="mut">받은 파일</div>
  <div class="big"><span id="files">0</span>개 · <span id="bytes">0 B</span> <span class="mut" id="speed"></span></div>
  <div class="mut" id="last" style="margin-top:6px;word-break:break-all"></div>
  <div class="mut" style="margin-top:10px">저장 위치: <code id="dest"></code> <span id="free"></span></div>
</div>
<div class="card">
  <div class="mut">PC → 폰 보내기</div>
  <div class="big"><span id="sFiles">0</span>개 · <span id="sBytes">0 B</span> 보냄 <span class="mut" id="sSpeed"></span></div>
  <div class="mut" id="sLast" style="margin-top:6px;word-break:break-all"></div>
  <div class="mut" style="margin-top:10px">아래 폴더에 파일이나 폴더를 넣으면 폰 화면의 <b style="color:#e8eaed">PC → 폰 받기</b> 탭에 나타납니다.</div>
  <div class="mut" style="margin-top:6px">보낼 폴더: <code id="outbox"></code> <span id="outSum"></span></div>
  <button id="openOut">보낼 폴더 열기</button>
</div>
<div class="card mut">
  <b style="color:#e8eaed">가장 빠른 방법: USB 테더링</b> <span id="usbState" class="pill"></span>
  <ol>
    <li>폰과 PC를 USB 케이블로 연결 (USB 3.x 케이블·포트 권장)</li>
    <li>폰: 설정 → 연결 → 모바일 핫스팟 및 테더링 → <b>USB 테더링</b> 켜기</li>
    <li>몇 초 뒤 위 주소가 <b>USB 테더링</b> 주소로 자동으로 바뀌면 QR을 다시 찍기</li>
  </ol>
  <div style="margin-top:8px">테더링 중에는 PC 인터넷이 폰 데이터를 쓸 수 있으니, 전송이 끝나면 USB 테더링을 꺼 주세요.</div>
</div>
<div class="card mut">
  <b style="color:#e8eaed">접속이 안 될 때</b>
  <ol>
    <li>폰과 PC가 <b>같은 Wi-Fi</b>(또는 폰 핫스팟)이거나 USB 테더링으로 연결돼 있는지 확인</li>
    <li>Windows 방화벽 창이 뜨면 <b>허용</b> (공용 네트워크 포함)</li>
    <li>VPN(NordVPN 등)이 켜져 있으면 끄거나 "로컬 네트워크 접근 허용"을 켜기</li>
    <li>주소가 여러 개면 위의 다른 주소 버튼을 눌러 시도</li>
  </ol>
</div>
<script src="https://cdnjs.cloudflare.com/ajax/libs/qrcode-generator/1.4.4/qrcode.min.js"></script>
<script>
const D = ${data};
const $ = id => document.getElementById(id);
function fmt(n){const u=['B','KB','MB','GB','TB'];let i=0;while(n>=1024&&i<4){n/=1024;i++}return (i?n.toFixed(n<10?2:1):n)+' '+u[i]}
let addrs = [], sel = null, sig = null, useHttp = false;
try { useHttp = localStorage.getItem('useHttp') === '1'; } catch {}
$('mode').onclick = () => { useHttp = !useHttp; try { localStorage.setItem('useHttp', useHttp ? '1' : '0'); } catch {} show(); };
function show(){
  let a = addrs.find(x => x.address === sel);
  if (!a) { $('url').textContent='네트워크 연결을 찾지 못했습니다'; $('via').textContent=''; $('alt').textContent=''; $('qr').style.display='none'; return; }
  // QR/큰 주소는 선택한 방식(HTTPS 기본, HTTP 선택 가능)으로, 나머지 하나는 아래에 작게 표시
  const main = useHttp ? a.httpUrl : a.url;
  $('url').textContent = main; $('alt').textContent = useHttp ? a.url : a.httpUrl;
  $('altLabel').textContent = useHttp ? '지금 QR은 HTTP 주소입니다(경고 없음, 화면이 꺼지면 전송이 멈춤). HTTPS 주소:' : '경고 없이 쓰는 HTTP 주소(화면이 꺼지면 전송이 멈춤):';
  $('mode').textContent = useHttp ? 'QR을 HTTPS 주소로 바꾸기' : 'QR을 HTTP 주소로 바꾸기';
  a = { ...a, url: main };
  $('via').textContent = a.usb ? 'USB 테더링 주소 (가장 빠름)' : a.virtual ? 'VPN/가상 어댑터 주소' : 'Wi-Fi/LAN 주소';
  $('via').className = a.usb ? 'usb' : '';
  if (typeof qrcode === 'function') { const q = qrcode(0,'M'); q.addData(a.url); q.make(); $('qr').innerHTML = q.createImgTag(6, 8); $('qr').style.display=''; }
  else $('qr').style.display = 'none';
  [...$('ifs').children].forEach(b=>b.classList.toggle('on', b.dataset.a===sel));
}
// 주소 목록이 바뀌면(USB 케이블을 나중에 꽂은 경우 등) 다시 그리고, USB가 새로 생기면 그 주소로 전환
function setAddrs(list){
  const s = JSON.stringify(list); if (s === sig) return;
  const hadUsb = addrs.some(a=>a.usb); sig = s; addrs = list;
  const usb = addrs.find(a=>a.usb);
  if (usb && !hadUsb) sel = usb.address;
  if (!addrs.some(a=>a.address===sel)) sel = addrs.length ? addrs[0].address : null;
  $('ifs').textContent='';
  addrs.forEach(a=>{const b=document.createElement('button');b.dataset.a=a.address;b.textContent=a.label+' · '+a.address;b.onclick=()=>{sel=a.address;show()};$('ifs').appendChild(b)});
  $('ifs').style.display = addrs.length < 2 ? 'none' : '';
  $('usbState').textContent = usb ? '연결됨' : '감지 안 됨';
  $('usbState').className = 'pill' + (usb ? ' on' : '');
  show();
}
setAddrs(D.addrs); $('dest').textContent = D.dest;
$('openOut').onclick = () => fetch('/open-send', { method: 'POST' });
let prev=null;
async function poll(){
  try{
    const s = await (await fetch('/status')).json();
    setAddrs(s.addrs);
    $('files').textContent = s.files.toLocaleString(); $('bytes').textContent = fmt(s.bytes);
    $('last').textContent = s.last ? '최근: ' + s.last : '';
    if (s.free != null) $('free').textContent = '(여유 ' + fmt(s.free) + ')';
    $('sFiles').textContent = s.sentFiles.toLocaleString(); $('sBytes').textContent = fmt(s.sentBytes);
    $('sLast').textContent = s.lastSent ? '최근: ' + s.lastSent : '';
    $('outbox').textContent = s.outbox;
    $('outSum').textContent = s.out.at ? '(파일 ' + s.out.files.toLocaleString() + '개 · ' + fmt(s.out.bytes) + ')' : '';
    const now = performance.now();
    if (prev) {
      const dt = (now-prev.t)/1000, v=(s.bytes-prev.b)/dt, w=(s.sentBytes-prev.o)/dt;
      $('speed').textContent = v>1024 ? '· '+fmt(v)+'/s' : '';
      $('sSpeed').textContent = w>1024 ? '· '+fmt(w)+'/s' : '';
    }
    prev = {b:s.bytes,o:s.sentBytes,t:now};
  }catch{ $('speed').textContent='· 서버가 꺼져 있습니다'; }
}
setInterval(poll, 1000); poll();
</script></main></body></html>`;
}

// ---------- start ----------

function makeServer(secure) {
  const onRequest = (req, res) => {
    handle(req, res).catch(err => {
      if (!res.headersSent) sendJson(res, 500, { error: String(err && err.message || err) });
      else res.destroy();
    });
  };
  const server = secure
    ? https.createServer({ ...loadCert(), highWaterMark: 1 << 20 }, onRequest)
    : http.createServer({ highWaterMark: 1 << 20 }, onRequest);
  server.requestTimeout = 0;      // 큰 동영상도 시간 제한 없이
  server.headersTimeout = 60000;
  server.keepAliveTimeout = 30000;
  server.timeout = 120000;        // 2분간 아무 데이터도 없으면 끊긴 연결로 간주
  return server;
}

// 포트가 사용 중이면 다음 번호로 넘어가며 연다. 실제로 열린 포트를 돌려준다.
function listen(server, port, triesLeft) {
  return new Promise((resolve, reject) => {
    const attempt = (p, left) => {
      const onError = err => {
        if (err.code === 'EADDRINUSE' && left > 0) attempt(p + 1, left - 1);
        else reject(err);
      };
      server.once('error', onError);
      server.listen(p, () => {
        server.removeListener('error', onError);
        server.on('error', e => console.error('\n  서버 오류:', e.message));
        resolve(p);
      });
    };
    attempt(port, triesLeft);
  });
}

async function start() {
  await queryAdapters();
  try {
    HTTP_PORT = await listen(makeServer(false), START_PORT, 20);
    HTTPS_PORT = await listen(makeServer(true), START_HTTPS_PORT, 20);
  } catch (err) {
    console.error('서버를 시작하지 못했습니다:', err.message);
    process.exit(1);
  }

  const printAddrs = () => {
    const addrs = lanAddresses();
    console.log('  폰에서 열 주소:');
    if (!addrs.length) console.log('    (네트워크 연결을 찾지 못했습니다)');
    for (const a of addrs) {
      const tag = a.usb ? `USB 테더링 - 가장 빠름 (${a.name})` : a.name + (a.virtual ? ' - VPN/가상 어댑터' : '');
      console.log(`    https://${a.address}:${HTTPS_PORT}/${TOKEN}/   [${tag}]`);
    }
    if (!addrs.some(a => a.usb)) console.log('    (USB 케이블 연결 후 폰에서 USB 테더링을 켜면 더 빠른 주소가 여기에 추가됩니다)');
  };

  {
    console.log('\n  폰 <-> PC 전송 서버가 켜졌습니다.\n');
    console.log('  받은 파일 저장 위치 : ' + DEST);
    console.log('  폰으로 보낼 폴더    : ' + OUTBOX);
    console.log('    (이 폴더에 넣은 파일이 폰 화면의 [PC → 폰 받기] 탭에 나타납니다)');
    printAddrs();
    console.log('    * 폰에 인증서 경고가 뜨면 [고급] -> [...(안전하지 않음)(으)로 이동] 을 누르세요 (처음 한 번).');
    console.log(`    * 예비(HTTP, 화면 켜짐 유지 안 됨): 같은 주소에서 https -> http, 포트 ${HTTPS_PORT} -> ${HTTP_PORT}`);
    console.log(`\n  PC 안내 화면(QR 코드): http://127.0.0.1:${HTTP_PORT}/`);
    console.log('  종료하려면 Ctrl+C 또는 이 창을 닫으세요.\n');
    if (!NO_OPEN && process.platform === 'win32') exec(`start "" "http://127.0.0.1:${HTTP_PORT}/"`);

    // 네트워크 어댑터 변화를 감시: USB 테더링을 나중에 켜도 주소가 자동으로 추가된다
    let sig = ifaceSignature(), busy = false;
    setInterval(async () => {
      const now = ifaceSignature();
      if (now === sig || busy) return;
      busy = true;
      try {
        await queryAdapters();
        sig = now;
        console.log('\n\n  네트워크 연결이 바뀌었습니다.');
        printAddrs();
        console.log('');
      } finally { busy = false; }
    }, 2000).unref();

    let last = '', lastIn = 0, lastOut = 0, shown = false;
    setInterval(() => {
      const key = [stats.files, stats.bytes, stats.sentFiles, stats.sentBytes].join();
      if (key === last) {
        if (shown) { process.stdout.write('\n'); shown = false; }
        return;
      }
      const vIn = stats.bytes - lastIn, vOut = stats.sentBytes - lastOut;
      last = key; lastIn = stats.bytes; lastOut = stats.sentBytes;
      if (process.stdout.isTTY) {
        const parts = [];
        if (stats.bytes || stats.files) parts.push(`받음 ${stats.files}개 · ${fmtBytes(stats.bytes)} · ${fmtBytes(vIn)}/s`);
        if (stats.sentBytes || stats.sentFiles) parts.push(`보냄 ${stats.sentFiles}개 · ${fmtBytes(stats.sentBytes)} · ${fmtBytes(vOut)}/s`);
        process.stdout.write(`\r  ${parts.join('  |  ')}        `);
        shown = true;
      }
    }, 1000).unref();
  }
}

start();
