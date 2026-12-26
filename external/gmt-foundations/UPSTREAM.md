# GMT Foundations

[William M. Feldman, GMT Foundations](https://github.com/willmfeldman/gmt-foundations)
at `bc1a40b12ff43e48f27b9bdb966a2fd89e05be71`, package version 0.7.0.
Keep the original [README](README.md), [Apache-2.0 licence](LICENSE) and
[third-party notices](THIRD_PARTY_NOTICES.md). Their links and instructions
describe the full upstream repository. None of the files listed as
third-party adaptations or vendored code occurs in the selection.

## Entry and scope

Import `GMTFoundations.GMT.ApproxTangent` explicitly. This entry reaches
all ten maintained modules below. Each name gives a relative source path
after replacing dots with slashes and appending the Lean suffix.

```text
GMTFoundations.Common.Hyperplane
GMTFoundations.Defs.Calculus
GMTFoundations.Defs.GMT
GMTFoundations.Defs.Setup
GMTFoundations.GMT.ApproxTangent
GMTFoundations.GMT.Basic
GMTFoundations.GMT.FlatPiece
GMTFoundations.GMT.Packing
GMTFoundations.GMT.Polar
GMTFoundations.GMT.Rectifiable
```

Both workspaces use Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The [adaptation](MODIFICATIONS.md) also uses the shared Tau Ceti
`d91980bdc255e6e50506be147ad9bcb88eb9fcc0` for the Lipschitz image bound.
The package has no dependency on LeanGeometry.

## Application

The [tangent client](../../test/LeanGeometryTests/GMTTangent.lean) concerns
a measurable set S in an open subset Ω of Euclidean n-space, with n ≥ 2.
Assume Tau Ceti countable (n − 1)-rectifiability and finite normalized
Euclidean Hausdorff measure of S intersected with each compact subset of Ω.
The target is a unique unit tangent plane at almost every point for
`μHE[n - 1].restrict S`.

- `GMTFoundations.GMT.measure_not_forall_exists_isGoodPiece` gives the
  required flat pieces at every tolerance 1 / (m + 2) outside a null set.
- `GMTFoundations.GMT.exists_tendsto_integral_blowup` gives one unit
  normal at such a point and convergence against every continuous,
  compactly supported real test function. The limiting measure is
  `μHE[n - 1]` restricted to the orthogonal hyperplane.

The client uses `hausdorffN_eq_zero_iff_euclidean` for the null remainder
of the Lipschitz cover. Both blow-up integrals already use `μHE[n - 1]`.
No general equality of `hausdorffN` and `μHE` is needed. LeanGeometry
supplies uniqueness of the plane. The normal may have either sign.
The scope leaves higher codimension and a measurable choice of the
tangent plane field open.

## Reproduction

Use a local Git repository containing the fixed revision. From the
LeanGeometry root with the shared dependencies available, run

```sh
python3 scripts/check_external.py --origin gmt-foundations "$checkout"
lake build --wfail +GMTFoundations.GMT.ApproxTangent +LeanGeometryTests.GMTTangent
python3 scripts/check_external.py --build
lake test --wfail
```

Compare the original and current Git blobs in the [map](SOURCE_MAP.json).
Follow the [maintenance procedure](../README.md#checking-and-updating)
and recheck both import orders on updates.
