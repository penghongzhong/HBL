#!/usr/bin/env bash
# Run from the root of HBL after building Original50Splice and its imports.
set -euo pipefail
folder="verification/v7_r13_20261210"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
cp "$folder/Driver.lean" "$temp/driver13.lean"
python3 - "$temp" <<'PY'
import sys
from pathlib import Path
d=Path(sys.argv[1])
base=Path('HBL/V7/Original50Moving.lean').read_text()
assert base.startswith('import HBL.V7.Original50Splice\n')
(d/'part13.base').write_text(base[base.index('\n'):]+'\n')
s=Path("HBL/V7/Original50Endpoint.lean").read_text()
assert s.startswith("import HBL.V7.Original50Moving\n")
(d/'part13.allaudit9').write_text(s[s.index('\n'):]+'\n')
(d/'go13').write_text('allaudit9')
PY
lake env bash -eu -c '
dir=$1
# Convert relative Lean search paths to absolute paths before changing directory.
export LEAN_PATH=$(python3 -c "import os; print(os.pathsep.join(map(os.path.abspath, os.environ[\"LEAN_PATH\"].split(os.pathsep))))")
cd "$dir"
lean -j1 --trust=0 -DwarningAsError=true driver13.lean &
pid=$!
while kill -0 "$pid" 2>/dev/null; do
  if [[ -f out13.allaudit9 ]]; then touch quit13; break; fi
  sleep 1
done
wait "$pid"
' _ "$temp"
cmp "$temp/out13.base" verification/v7_r12_20261210/Original50Moving.txt
cat "$temp/out13.allaudit9"
cmp "$temp/out13.allaudit9" "$folder/Original50Endpoint.txt"
