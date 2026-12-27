#!/usr/bin/env bash
# Temporary candidate-side P8.4 rehearsal. The separate policy job selects the real projects.
set -euo pipefail
cd "$(dirname "$0")/.."
test "$(git rev-parse HEAD)" = "$GITHUB_SHA"
test "$(git rev-parse refs/remotes/origin/main)" = "$POLICY_SHA"
test "$(git rev-parse HEAD^{tree})" = "$TREE"
git diff --exit-code HEAD
export LEAN_NUM_THREADS=1
policy=$(mktemp -d)
for file in ci_scope.py retirement.py RetirementAudit.lean; do
  git cat-file blob "$POLICY_SHA:scripts/$file" > "$policy/$file"
done
test "$(cd "$policy" && sha256sum ci_scope.py retirement.py RetirementAudit.lean | sha256sum | cut -d' ' -f1)" = "$DIGEST"

# Read the proposed additions independently of the active registry.
# Exercise precisely the deployed replacement commands while both packages still exist.
POLICY="$policy" python3 -I -B -u - <<'PY'
import os, sys
sys.path.insert(0, os.environ["POLICY"])
import ci_scope as ci
import retirement as policy
base = policy.Tree(ci.git, os.environ["POLICY_SHA"])
head = policy.Tree(ci.git, os.environ["GITHUB_SHA"])
proposed = head.json("scripts/p8-proposed.json")
if set(proposed) != {ci.KAWA, ci.BRIDGE}:
    sys.exit("Expected two proposed paper retirements")
owners = {}
for package in (ci.KAWA, ci.BRIDGE):
    if (not head.config(package) or head.owned(package) != base.owned(package)
            or package in head.registry):
        sys.exit("Expected intact, active original " + package)
    entry = proposed[package]
    policy.historical(base, package, entry)
    policy.successor(head, package, entry, initial=True)
    for key, target in entry["declarations"].items():
        source = key.partition("::")[2]
        if owners.setdefault(target, source) != source:
            sys.exit("Conflicting replacement for " + target)
    print("P8 proposal", package, policy.digest(entry))
policy.run(proposed)
PY
lake env python3 -Bu scripts/check_kawa.py
roots=(LeanGeometry.KahlerRicciFlow.{NegativeClass,PotentialAndVolume,LegacyLecture,LegacyIntegration})
for mode in project adapted; do
  extra=()
  if [[ "$mode" == project ]]; then extra=(--objects .lake/build/lib/lean); fi
  echo "P8 replay start $mode"
  lake env python3 -Bu scripts/kawa/replay.py "$mode" "${extra[@]}" --verbose "${roots[@]}"
  echo "P8 replay complete $mode"
done
git diff --exit-code HEAD
echo "P8 coexistence $GITHUB_SHA $TREE"
