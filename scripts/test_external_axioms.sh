#!/usr/bin/env bash
# Exercise the actual kernel traversal, including a transitive private axiom.
set -euo pipefail
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
cp lean-toolchain "$d/"
audit="$PWD/test/independent/LibraryAxioms.lean"
cd "$d"
cat > lakefile.toml <<'TOML'
name = "Negative"
[[lean_lib]]
name = "Negative"
roots = ["Negative", "Hidden"]
TOML
cat > Hidden.lean <<'LEAN'
private axiom extra : False
theorem bad : False := extra
LEAN
cat > Negative.lean <<'LEAN'
import Hidden
private theorem dependency : False := bad
LEAN
lake build --wfail +Negative
reject() {
    local pattern=$1
    shift
    if lake env lean -DwarningAsError=true --run "$audit" --external "$@" > log 2>&1; then
        echo "Audit unexpectedly accepted $*" >&2
        exit 1
    fi
    grep -E "$pattern" log
}
reject 'Unexpected axiom .*extra in .*dependency' Negative
reject 'distinct external modules' Negative Negative
