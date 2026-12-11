@echo off
chcp 65001 >nul
cd /d "%~dp0"
where node >nul 2>nul
if errorlevel 1 (
  echo 未检测到 Node.js，将直接打开离线阅读版。
  start "" "%~dp0START.html"
  exit /b 0
)
node scripts/serve.mjs --open
pause
