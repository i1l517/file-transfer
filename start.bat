@echo off
rem Double-click to start. Drag a folder onto this file to save into that folder.
cd /d "%~dp0"
where node >nul 2>nul
if errorlevel 1 (
  echo Node.js is not installed. Install it from https://nodejs.org
  pause
  exit /b 1
)
node server.js %*
pause
