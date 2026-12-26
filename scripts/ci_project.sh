#!/usr/bin/env bash
# One invocation per selected project, launched from the checkout root.
# Never inherit the bridge's LEAN_PATH when checking its parent.
set -euo pipefail
cd "$1"
# Keep inherited Mathlib settings from redirecting CI to a different cache.
# A successful fetch establishes no producer-side strict build result.
unset MATHLIB_CACHE_GET_URL MATHLIB_CACHE_BASE_URL MATHLIB_CACHE_FROM MATHLIB_CACHE_REPO_SCOPE
lean --version
lake --version
if [[ "$1" == . ]]; then
  # Paper packages have their own toolchain pins.
  expected=$(jq -er '.project.lean_revision' docs/upstreams.json)
  actual=$(lean --githash)
  if [[ "$actual" != "$expected" ]]; then
    echo "Lean revision $actual differs from docs/upstreams.json ($expected)" >&2
    exit 1
  fi
fi
lake exe mathlib/cache --cache-from=master get

# @ uses defaultTargets. test_ci.py checks the no-argument library driver.
driver=$(python3 -c 'import tomllib; print(tomllib.load(open("lakefile.toml", "rb"))["testDriver"])')
lake build --wfail @ "@/$driver"

case "$1" in
  .)
    lake env bash --noprofile --norc -exo pipefail <<'LEAN_CHECKS'
lean -DwarningAsError=true --run test/independent/LibraryAxioms.lean
lean -DautoImplicit=false -DwarningAsError=true examples/starter/GeometryStarter.lean
lean -DwarningAsError=true test/independent/PaperLibImports.lean
lean -DwarningAsError=true test/independent/DLSMain.lean
lean -DwarningAsError=true test/independent/IlmanenFlowAxioms.lean
lean -DwarningAsError=true test/independent/QValuedAxioms.lean
lean -DwarningAsError=true test/independent/DLSIntrinsic.lean
python3 scripts/check_knowledge_map.py
LEAN_CHECKS
    # Also run the documented Mathlib-only entry without the root's LEAN_PATH.
    lake -f examples/starter/mathlib.toml --wfail lean examples/starter/GeometryStarter.lean -- \
      -DautoImplicit=false -DwarningAsError=true
    git diff --exit-code HEAD -- lake-manifest.json
    ;;
  papers/Tosatti-KAWA)
    lake env python3 scripts/check.py --jobs 2
    cmp .lake/audit/axioms.tsv docs/axioms.tsv
    cmp .lake/audit/edges.tsv docs/edges.tsv
    ;;
  papers/Tosatti-KAWA/QinBridge)
    lake env python3 ../scripts/check.py --jobs 1
    cmp .lake/audit/axioms.tsv ../docs/qin-axioms.tsv
    cmp .lake/audit/edges.tsv ../docs/qin-edges.tsv
    ;;
  *) exit 1 ;;
esac
