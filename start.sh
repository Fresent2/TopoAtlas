#!/usr/bin/env sh
set -eu
cd "$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
if ! command -v node >/dev/null 2>&1; then
  printf '%s\n' '未检测到 Node.js。请直接打开 START.html，或安装 Node.js 20.11 及以上版本。'
  exit 1
fi
node scripts/serve.mjs --open
