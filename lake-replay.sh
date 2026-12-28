set -euo pipefail
p=$(cd "$(dirname "$0")" && pwd)
d=$(mktemp -d /tmp/lakePC5411.XXXXXX)
echo "$d"
mkdir -p "$d/submission" "$d/.lake"
cp "$p"/{lakefile.toml,lake-manifest.json,lean-toolchain} "$d/"
cp "$p"/submission/*.lean "$d/submission/"
export PATH="/opt/lean-env/elan/toolchains/leanprover--lean4---v4.35.0/bin:/opt/lean-env/bin:$PATH"

pk=/opt/lean-env/PhysLean/.lake/packages
mkdir -p "$d/.lake/packages"
cd "$d"
python3 - <<'PY'
import json,subprocess,pathlib
from pathlib import Path
for pkg in json.load(open('lake-manifest.json'))['packages']:
 path=Path('/opt/lean-env/PhysLean/.lake/packages')/pkg['name']
 actual=subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True).strip()
 assert actual==pkg['rev'],(pkg['name'],actual,pkg['rev'])
 (Path('.lake/packages')/pkg['name']).symlink_to(path,target_is_directory=True)
PY
lake build >out 2>&1 || { tail -18 out;exit 1; }
grep -E 'warning:|error:|sorryAx' out && exit 1
tail -8 out
cp out "$p/lake_output.txt"
