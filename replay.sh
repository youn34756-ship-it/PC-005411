set -eo pipefail
p=$(cd "$(dirname "$0")" && pwd)
s="$p/submission"
d=$(mktemp -d /tmp/pc5411.XXXXXX)
echo "$d"
cp "$s"/*.lean "$d/"

export PATH="/opt/lean-env/elan/toolchains/leanprover--lean4---v4.35.0/bin:/opt/lean-env/bin:$PATH"
export LEAN_PATH=.
pk=/opt/lean-env/PhysLean/.lake/packages
export LEAN_PATH=".:$(printf '%s:' "$pk"/*/.lake/build/lib/lean)"

cd "$d"
lean --version | tee out
test "$(git -C "$pk/mathlib" rev-parse HEAD)" = "56a005855ea17e0b0958f73ec801ae140b0a1679"
for n in $(cat "$p/order.txt"); do
 echo "lean -j4 -o $n.olean $n.lean" >>out
 lean -j4 -o "$n.olean" "$n.lean" >>out 2>&1 || { tail -30 out;exit 1; }
done
grep -nE 'error:|warning:|sorryAx' out && exit 1
tail -5 out
cp out "$p/check_output.txt"
