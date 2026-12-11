@echo off
setlocal
pushd "%~dp0lean" || exit /b 1
if exist "%~dp0.local\lean\bin\lake.exe" set "PATH=%~dp0.local\lean\bin;%PATH%"
lake build
set "BUILD_STATUS=%ERRORLEVEL%"
popd
exit /b %BUILD_STATUS%
