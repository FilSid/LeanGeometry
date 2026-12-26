# RemovableSingularityLean area formula

[Antonio De Rosa, Aria Halavati, Ling Wang and contributors](https://github.com/lwmath/RemovableSingularity)
at `707c171f82c819c1fdc1cf8373f3be1ea1e0fc83`.
See the original [README](README.md) and [Apache-2.0 licence](LICENSE).
The README describes the full project. Its internal links and commands refer
to the original repository. The selection has no nested sources or separate
NOTICE. The Lean file retains the original copyright.

## Scope

Import `RemovableSingularityLean.FiniteGenus.AreaFormula` explicitly.
This is the only selected module. It imports Mathlib's Jacobian and
measurable derivative modules. Both workspaces use Lean 4.36.0 and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. No part of the
upstream removal theorems or their additional inputs is required.

- `RemovableSingularityLean.FiniteGenus.area_formula_count` integrates
  the absolute Jacobian against a measurable nonnegative target weight.
  It counts fibers using the counting measure. The self-map must be
  differentiable at every point of the measurable domain. Critical
  points and infinite fibers are allowed. The same additive Haar measure
  is used on both copies of the finite-dimensional real normed space.
- `RemovableSingularityLean.FiniteGenus.area_formula_charts` counts
  distinct labeled points over a target value across countably many
  charts. The labels are injective on each piece and their images
  must be disjoint. The coordinate maps can overlap on the target.

Both theorems include almost-everywhere measurability of the weighted count.
They concern equal dimensions. Use the separate Gram Jacobian results
for parametrizations in higher codimension.

## Reproduction

Use a local Git repository containing the exact revision above. Run at
the LeanGeometry root with the shared dependencies in place.

```sh
python3 scripts/check_external.py --origin removable-singularity "$checkout"
lake build --wfail +RemovableSingularityLean.FiniteGenus.AreaFormula +LeanGeometryTests.AreaFormula
python3 scripts/check_external.py --build
lake test --wfail
```

The [source map](SOURCE_MAP.json) records both Git blob IDs for every
selected path. Review the [changes](MODIFICATIONS.md) and follow the
[maintenance procedure](../README.md#checking-and-updating) on updates.
