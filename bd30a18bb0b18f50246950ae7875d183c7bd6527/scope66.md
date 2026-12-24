# P6.6 mathematical scope at 2eec32e

The comparison covers all 287 paths from base and merge base
`2b22c85444be823e052204b37bd1d9298de13c69` to
`2eec32e617d0ad7977b848c3fe5435e3ebd61aef`. The [scope table](scope66.tsv)
lists **107 expected targets in 27 main-library groups**. Each row identifies
one public import, an archived mathematical client and the exact arguments
for repeated `--expect`. Starter needs a separate report. This inventory
records static checks only.

## Reconstructing the scope

- Groups 01–26 retain the 106 targets in
  `b69f52c3292e2a958bca31bde1a04c6713e31c1b:f919e7f61f1fae4f7d07147ffc618a57dd9202ae/claims.txt`.
  The 101 rows in `scope.tsv` and five in `extra.tsv` match that list exactly.
  Group 23 includes Mathlib's restriction identity. Group 24 includes
  LeanGeometry's `CovariantDerivative.trivial_contMDiff` instance and two
  Tau Ceti results. Group 25 uses Mathlib's tangent norm theorem. The four
  upstream uses retain the required `import::name` spelling.
- Group 27 adds `LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff`
  from `0e54ddf7f9ff3d4f597a0c61edd40f318bef12c2`, reviewed in evidence
  `9e418a5cf0700eae68bc0fd9f7f5c2cf5d5c3b94`. The two private estimates
  belong with the theorem. It transfers an existing unit tangent for Borel
  sets with local finiteness and negligible added area. Almost-everywhere
  existence on chart pieces remains open.
- The 57 changed files under `LeanGeometry/` partition into 25 defining modules
  and 32 paths from `70cde24f2620bbc169cbec83bab87d159147cfd9/history/files.tsv`.
  A scan of explicit public definitions, structures and theorems in those 25
  modules matched the 101 historical declarations plus transfer. The 32 paths
  cover re-exports, moved declarations, import changes and private proofs.
  Only `GMT.lean` changed again after P6.1, adding the transfer import.
  The separate root entry is unchanged since P6.1. The earlier comparison
  of 123 existing names found 51 changes of defining module.

The sorted list of 107 UTF-8 names, one per line with a final newline, has
SHA-256 `34960e1f5c4ddea8c534ceae786e8a18b34d55beafefc5a621dde5d113dc28fd`.
From a clone containing the source and evidence histories, reproduce this
without reading any verdict or certificate.

```bash
set -euo pipefail
p61=f919e7f61f1fae4f7d07147ffc618a57dd9202ae
p64=0e54ddf7f9ff3d4f597a0c61edd40f318bef12c2
head=2eec32e617d0ad7977b848c3fe5435e3ebd61aef
base=2b22c85444be823e052204b37bd1d9298de13c69
test "$(git rev-parse HEAD)" = "$head"
test "$(git merge-base "$head" "$base")" = "$base"
{
  git show "b69f52c3292e2a958bca31bde1a04c6713e31c1b:$p61/claims.txt"
  echo LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff
} | LC_ALL=C sort | sha256sum
git diff --name-only "$p61" "$head" -- '*.lean'
git diff --exit-code "$p64" "$head" -- '*.lean' '*lean-toolchain' '*lakefile.toml' '*lake-manifest.json' compat
git diff --no-renames --name-only -z "$base" "$head" | xargs -0 python3 -B scripts/check_contribution.py --plan
python3 -B scripts/check_dependency_lock.py
python3 -B scripts/check_imports.py LeanGeometry.GMT.Rectifiable.TangentTransfer LeanGeometry.GMT
```

## What needs a current decision

All 27 historical review groups matched the expected modules, declarations
and providers. The archived clients in the table each import the indicated
LeanGeometry module directly. Their bytes agree between the original evidence
snapshots and `f0cbe21e4fc33dca3a9ec384cbb205419dec231a`. The 90 local modules
reachable from the original 26 imports are unchanged since P6.1. The current
library and test trees are identical to the transfer revision. The actual
toolchains, Lake locks and compatibility packages are unchanged.
The translated `docs/upstreams.json` changed its digest. Check it against
the current tree, where the dependency checker reports 18 locked packages.

Use those comparisons in current independent reviews. Check the revised
source descriptions, examples and downstream calls, then run fresh strict
checks, inspect provenance and reissue records for this head. The editorial
checks in the earlier `2eec32e` evidence do not supply these verdicts.

- The transfer import reaches the GMT umbrella and root. Retest
  `TangentTransfer`, `IlmanenFlow`, `PaperLibSmoke`, `QValued`,
  `QValuedIntegration` and `QValuedInterval`. The static independent
  clients are `DLSMain`, `GaussianDensityPublic`, `IlmanenFlowAxioms`,
  `InitialGaussianPublic` and `PaperLibImports`. Include the root and
  no-inclusion clients in the transfer evidence. Preserve the distinction
  between a half-plane edge and a half-weight plane, and the strict
  interval condition for no creation.
- `SliceRectifiability.lean` matches the reviewed private P6.2 client
  `2173b9e75bf482a6f8d441514309a97cc5674baa/clients/Integrated.lean`
  byte for byte. Check it with `FixedTimeSlice`. Its graph identity uses
  pushed-forward material area. Equality with normalized Hausdorff area
  on an embedded image, unit blow-up and GMT-stack 14.6.2 remain open.
- Starter's weighted Gaussian positivity proof and configurations are
  unchanged since P6.1. Use the historical `reuse-early/clients/starter.lean`,
  `starter-tests.lean` and `starter-axioms.lean` with the downstream build
  and root Mathlib-only entry. A new independent verdict and combined
  command log with its digest are required.
- The first workflow rollout selects root, Tosatti-KAWA and QinBridge.
  Verify both paper projects under their own locks and compare their
  audit tables. Changes to the papers cover documentation, generation
  and recursive audit discovery. No paper Lean source, stdin client,
  configuration or pin changed, so the contribution plan requests package
  evidence only for Starter in addition to main.
