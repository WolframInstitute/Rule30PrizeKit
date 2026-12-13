#!/usr/bin/env bash
# Usage: bash graphs.sh [full]  (full also checks the 85-cell reduction)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
for name in ranks lift eastpaths; do
  g++ -O3 -Wall -std=c++17 "$here/$name.cpp" -o "$name"
done
./ranks 68 emit proof.bin >generated.txt
./ranks 68 replay proof.bin >budget.txt
cmp generated.txt budget.txt
cmp "$here/budget.txt" budget.txt
tail -12 budget.txt
sha256sum proof.bin
./lift all 68 >audit68.txt
python3 - <<'PY'
from pathlib import Path
a=Path('audit68.txt').read_text().splitlines()
b=Path('budget.txt').read_text().splitlines()
assert len(a)==68
for w,x in enumerate(a,1):
    y=b[w-1].split()
    x=x.split()
    assert x[:3]==[y[1],y[5],y[7]],(w,x,y)
    assert x[3]=='['+','.join(y[9:-2])+',]',(w,x,y)
print('Independent edge lift agrees on counts and return sets at all 68 widths')
PY
if [ "${1:-}" = full ]; then
  ./ranks 85 graph >extended.txt
  ./eastpaths graph85.bin >paths.txt
  cmp "$here/paths.txt" paths.txt
  tail -4 paths.txt
fi
