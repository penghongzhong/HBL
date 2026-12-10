#!/usr/bin/env bash
# Run from the repository root after building the imports listed in Original50Virial.lean.
set -euo pipefail
folder="verification/v7_r14_20261211"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
cp "$folder/Driver.lean" "$temp/driver14.lean"
python3 - "$temp" <<'PY'
import sys
from pathlib import Path
d=Path(sys.argv[1])
s=Path("HBL/V7/Original50Virial.lean").read_text()
head,b=s.split('\n\n',1)
assert (d/'driver14.lean').read_text().startswith('import Lean.Elab.Frontend\n'+head+'\nrun_elab do')
(d/'part14.all8').write_text('\n'*(head.count('\n')+2)+b)
(d/'go14').write_text('all8')
PY
lake env bash -eu -c '
dir=$1
# Convert relative Lean search paths to absolute paths before changing directory.
export LEAN_PATH=$(python3 -c "import os; print(os.pathsep.join(map(os.path.abspath, os.environ[\"LEAN_PATH\"].split(os.pathsep))))")
cd "$dir"
lean -j1 --trust=0 -DwarningAsError=true driver14.lean &
pid=$!
while kill -0 "$pid" 2>/dev/null; do
  if [[ -f out14.all8 ]]; then touch quit14; break; fi
  sleep 1
done
wait "$pid"
' _ "$temp"
cat "$temp/out14.all8"
cmp "$temp/out14.all8" "$folder/Original50Virial.txt"
