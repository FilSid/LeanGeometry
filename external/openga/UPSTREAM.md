# OpenGA

[CloK-Lab/OpenGA](https://github.com/CloK-Lab/OpenGA) at
`91145620382c5e7d138ebaa77f921b316161b95d`, Lean 4.33.1.
Keep the original [README](README.md) and [Apache-2.0 licence](LICENSE).
Only the listed OpenGA modules are distributed. The README describes the
whole upstream project. Its other links and commands refer to that tree.

## Scope

The entries below are paths relative to this package, with dots replacing
slashes and the Lean suffix omitted. The root imports parametrization
through [GMT](../../LeanGeometry/Imports/GMT.lean). No Qin import occurs
in this closure. Use Lean 4.36.0 and the root Mathlib commit.

```text
OpenGALib.Algebraic.Auxiliary.OrthonormalBasisDiagonal
OpenGALib.Analysis.AreaEnergy
OpenGALib.Analysis.AreaEnergy.LinearMap
OpenGALib.GeometricMeasureTheory.Grassmannian
OpenGALib.GeometricMeasureTheory.Varifold
OpenGALib.GeometricMeasureTheory.Varifold.WeightedMap
OpenGALib.GeometricMeasureTheory.Varifold.Parametrization
OpenGALib.GeometricMeasureTheory.Varifold.AreaEnergy
OpenGALib.GeometricMeasureTheory.Varifold.Convergence
OpenGALib.GeometricMeasureTheory.Varifold.Atomic
```

## Reproduction

Check out the source revision, then run
`python3 scripts/check_external.py --origin openga "$checkout"` at
the LeanGeometry root. The [map](SOURCE_MAP.json) indexes original and
current Git blobs by path. Compare those blobs for each change.
The [maintenance procedure](../README.md#checking-and-updating) covers
updates. Run the external audit and root tests after each change.
