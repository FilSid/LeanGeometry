#!/usr/bin/env bash
# One invocation per selected project, launched from the checkout root.
set -euo pipefail
if [[ "$1" != . ]]; then
  echo "No active CI project at $1" >&2
  exit 1
fi
# Use only the selected Mathlib cache source. A fetch supplies no strict build evidence.
unset MATHLIB_CACHE_GET_URL MATHLIB_CACHE_BASE_URL MATHLIB_CACHE_FROM MATHLIB_CACHE_REPO_SCOPE
lean --version
lake --version
python3 scripts/check_independent.py --compiler-only
lake exe mathlib/cache --cache-from=master get

# @ uses defaultTargets. test_ci.py checks the no-argument library driver.
driver=$(python3 -c 'import tomllib; print(tomllib.load(open("lakefile.toml", "rb"))["testDriver"])')
lake build --wfail @ "@/$driver"

# This includes the source maps, import boundaries and licensing checks.
python3 scripts/check_external.py --build
lake env bash --noprofile --norc -exo pipefail <<'LEAN_CHECKS'
lean -DwarningAsError=true --run test/independent/LibraryAxioms.lean
lean -DautoImplicit=false -DwarningAsError=true examples/starter/GeometryStarter.lean
# The deployed selector predating this change has no output. Keep full
# retirement checks during rollout and when the transition is uncertain.
if [[ ${PAPER_RETIREMENT:-} == false ]]; then
  python3 scripts/check_independent.py --ci routine
else
  python3 scripts/check_independent.py --ci retirement
  cmp .lake/kawa-audit/axioms.tsv docs/kawa-audits/axioms.tsv
  cmp .lake/kawa-audit/edges.tsv docs/kawa-audits/edges.tsv
fi
python3 scripts/check_samples.py --built
python3 scripts/check_knowledge_map.py
LEAN_CHECKS
# Also run the documented Mathlib-only entry without the root's LEAN_PATH.
lake -f examples/starter/mathlib.toml --wfail lean examples/starter/GeometryStarter.lean -- \
  -DautoImplicit=false -DwarningAsError=true
git diff --exit-code HEAD -- lake-manifest.json
