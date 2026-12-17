# Ilmanen (1995): 修正版定理 3

**In progress.** This page records the corrected Theorem 3. Theorems 1, 2
and 4 remain open in the formalization. See the [roadmap](../../roadmap/README.md)
for the next steps. Import `LeanGeometry.Geometry.Submanifold.CurvatureEstimate`
for the estimate or `LeanGeometry.MeanCurvatureFlow.TangentFlow.UnitComponents`
for the intermediate component limits.

Tom Ilmanen, [*Singularities of Mean Curvature Flow of Surfaces*（1995，Preliminary Version）](https://arxiv.org/pdf/2601.21133v1#page=6)，第 6 页定理 3，式 (10)。

本库在 **`0 < ε ≤ 1`** 下形式化式 (10)，保留原常数与连通分支修正项。印刷版的任意 `ε > 0` 不成立：半径参数 `R = 2` 的平坦开圆盘取 `ε = 13` 就是反例。主入口允许空材料面，积分按浸入的诱导面积在材料面上计重；适当性针对开外球，而不是整个环境空间。

| Lean 声明 | 对应内容 |
| --- | --- |
| [`LeanGeometry.Ilmanen1995.correctedLocalCurvatureEstimate_of_smoothImmersion`](../../LeanGeometry/Ilmanen1995/SmoothMaterialLocalCurvatureEstimate.lean#L113) | 从实际光滑材料浸入出发，使用诱导面积、曲率、面积比与封帽亏格。扩展非负值形式把有限的分支修正项移到左边。 |
| [`RelativeImmersedSurfaceSlice.correctedLocalCurvatureEstimate`](../../LeanGeometry/Ilmanen1995/RelativeLocalCurvatureEstimate.lean#L43) | 原图册接口：在有限均曲率能量及面积比、亏格上界下给出实数积分形式。 |
| [`RelativeImmersedSurfaceSlice.correctedLocalCurvatureEstimate_extended`](../../LeanGeometry/Ilmanen1995/RelativeLocalCurvatureEstimate.lean#L91) | 同一图册接口的扩展值版本。上述两个图册声明在 `LeanGeometry.Ilmanen1995` 命名空间下。 |

使用 `import LeanGeometry` 或 `import LeanGeometry.Ilmanen1995.SmoothMaterialLocalCurvatureEstimate`。式 (9) 用于证明中的正规球截面，不登记为任意紧浸入曲面的独立定理。定理 1、2、4 不计入已验收成果。

[完整陈述审计与修正说明](../../docs/research-progress.md) · [普通浸入的公开入口测试](../../test/LeanGeometryTests/IlmanenSmoothImmersion.lean) · [验收 PR #5](https://github.com/FilSid/LeanGeometry/pull/5)
