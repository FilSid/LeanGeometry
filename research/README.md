# Independent research snapshots

## The static coordinate plane

[Flat.lean](flat/Flat.lean) uses the pinned PaperLib flow on the coordinate
hyperplane in ℝⁿ⁺¹, including n = 0. The client takes any time set for the
cyclic integral Brakke property. For the constant flow defined at all times
it combines the on-plane and off-plane formulas. Gaussian density is one
exactly when the spatial point belongs to the plane. See the
[axioms](flat/flat-client.log) and [rejected zero substitution](flat/flat-negative.log).

For reproduction, use a disposable, fully prepared checkout at
`f2d5ae9cb53fabfc375861db1970cb97fe18b293` with access to the pinned
PaperLib Git objects. Use the original sparse layout to reproduce the four
extra source files in [flat.json](flat/flat.json). The experiment copies
the selected dependency trees and uses Lake package overrides. It adds no
permanent library import. `E` points to this archive's root. Run from the
source checkout, copying the historical script so it cannot overwrite records.

```sh
scratch=$(mktemp -d)
cp "$E/research/flat/Flat.lean" "$E/research/flat/flat.py" "$scratch/"
python3 "$scratch/flat.py" "$scratch/experiment"
```

In this run [six upstream modules](flat/flat-build.log) were built from
source. Existing dependencies were warm. Inspect the two reported type
errors in the negative control, since a nonzero exit alone could also mean
a missing dependency.

## Candidate migrations retained for later comparison

All paths below are relative to [upgrade](upgrade/). These are trial
edits. Keep the main project's pins unchanged. The following source
patches passed `git apply --check` separately on this batch's code, with
the PaperLib patch checked inside its locked checkout. Repeat the checks
in separate, disposable source trees. No new 4.37 or 4.38 build was run here.

- `4.37.0.patch` and `4.38.0-rc2.patch` are alternatives for the
  Mathlib-only subset based on `b31af6e75a6d27c1f2aec35adf052b9e53dde15e`.
  Each matching `-inputs.json` gives the original roots and Git pins.
  Preserve public narrow clients. Check transitive axioms with proof bodies
  available where required by the target toolchain.
- `4.37-trace.patch` is a separate trace-theory trial based on
  `cef5d789161398ee9c1db6940784755faa78dde7`. Use Mathlib
  `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` and Tau Ceti
  `8da081f38942c3b2b4930ac863f772106d6ef9d8`.
- For the related PaperLib trial use the same pins, the corresponding
  OpenGA compatibility sources and `4.37-compat.patch` for the LeanGeometry
  callers. In [merged.json](upgrade/paperlib/merged.json) each of 48 files
  has its exact source revision and blob from
  [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers).
  Keep the 36 newer files untouched. Restore the [12 missing paths](upgrade/paperlib/only-missing.txt)
  from the recorded older commit into the candidate tree and apply
  `paperlib/4.37-all.patch` there. This is a historical modification of
  those upstream sources under [their license](upgrade/paperlib/LICENSE).
  Preserve upstream headers and attribution. The original clients are
  [Brakke](upgrade/paperlib/brakke.lean), [shrinking sphere](upgrade/paperlib/sphere.lean)
  and [general first variation](upgrade/paperlib/volume.lean). Adjacent logs
  record earlier axiom checks. Recheck availability and conventions on the
  actual upgrade target before retaining any local fallback.

The original repository, dependency licenses, attribution and historical
contributor rights continue to apply to the excerpts in these trial patches.
