# PaperLib changes

## 2026-12-26 · P7.4a

Source [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
at `91adefe6461210c45db016e24d90cbff62062886`.
The 48 Lean files, [original README](README.md), [licence](LICENSE) and
[toolchain](lean-toolchain) are identical to their Git blobs. Each row
of [the source map](SOURCE_MAP.json) records the original and local Git
object IDs in order. The only differing row is [lakefile.toml](lakefile.toml).

* Keep the upstream compiler options and platform-independent setting.
  Replace the upstream glob by the 48 explicit module roots to cover
  every selected module, including the test closure.
* Pin Mathlib and Tau Ceti to the shared root commits. The selection
  imports 55 distinct Mathlib modules and 183 distinct Tau Ceti modules
  directly. It needs neither cslib nor cslib-frontier. Omit unrelated
  requirements, full-project executables, cache and lint drivers.
* Use a relative path from the root. Ordinary builds read the selected
  sources without a Formal Papers checkout or sparse preparation step.

The change preserves definitions, statements, proofs, visibility,
instances and module names. The library's compatibility modules remain
explicit imports. The original sparse checkout and this selection each
contain 2,875,065 bytes in the same 48 Lean files, compared with 84,018
Lean files and 4,543,136,632 bytes under the entire upstream `PaperLib/`
directory. The local package avoids acquiring that repository during
routine builds. The selection does not extend support to arbitrary
Formal Papers imports.

## Regression scope

[GrassmannianCompat](../../test/LeanGeometryTests/GrassmannianCompat.lean),
[VarifoldVariation](../../test/LeanGeometryTests/VarifoldVariation.lean)
and [DensityCompat](../../test/LeanGeometryTests/DensityCompat.lean)
check representations, first variation and stationary monotonicity.
[BrakkeCompat](../../test/LeanGeometryTests/BrakkeCompat.lean) and
[BrakkeMultiplicity](../../test/LeanGeometryTests/BrakkeMultiplicity.lean)
check whole-space conversion, integer weights, disappearance and
endpoint behavior. [PaperLibSmoke](../../test/LeanGeometryTests/PaperLibSmoke.lean)
and [PaperLibEndpoints](../../test/LeanGeometryTests/PaperLibEndpoints.lean)
exercise both import orders, shrinking spheres before extinction, time
restriction and volume variation. Keep local finiteness at every time
distinct from almost-everywhere integrality. The signed derivative test
requires a point of nonzero curvature and checks both velocity signs.

Follow the [source instructions](UPSTREAM.md) to recheck coverage and
all transitive axioms. If the switch must be reverted, restore the old
requirement, lock, sparse setup and associated CI rules together before
removing the local package. Rebuild the comparison and test modules.
