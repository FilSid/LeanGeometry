# Huisken (1990): Mean curvature flow monotonicity

Gerhard Huisken, [*Asymptotic behavior for singularities of the mean curvature flow*](https://doi.org/10.4310/jdg/1214444099), JDG 31 (1990), pp. 285–299. 本库已验收范围为定理 3.1 与推论 3.2。

下列声明位于 `LeanGeometry.Huisken1990.SmoothHypersurfaceFlow` 命名空间。推荐 `import LeanGeometry.MeanCurvatureFlow.Monotonicity`；`import LeanGeometry` 和旧的直接导入 `LeanGeometry.Huisken1990.NativeMonotonicity` 仍然可用。此表登记原文陈述；同一主题入口也提供任意空间极点的普通流单调公式。

| 原文位置 | Lean 声明 | 对应内容 |
| --- | --- | --- |
| 定理 3.1，第 288 页 | [`gaussianArea_derivative`](../../LeanGeometry/Huisken1990/NativeMonotonicity.lean#L87) | 普通光滑流的反向高斯加权面积导数，极点为 \((0,t_0)\)。 |
| 推论 3.2，第 289 页 | [`rescaledArea_derivative`](../../LeanGeometry/Huisken1990/NativeMonotonicity.lean#L116) | 满足原文式 (4) 的重标度流的加权面积导数。 |
| 推论 3.2 与第 287 页式 (3) | [`rescaledArea_derivative_of_ordinary`](../../LeanGeometry/Huisken1990/NativeMonotonicity.lean#L143) | 将 3.2 直接应用于按式 (3) 变换的普通流；与上一行是同一文献结果。 |

声明使用紧致无边界材料流形与光滑超曲面浸入，在开放时间域内求导。推论 3.2 中引用的重标度速度是原文式 (4)，面积积分取相应重标度时间切片。3.4、3.5 和 5.4 不属于此次验收范围。

[完整陈述审计](../../docs/research-progress.md#huisken-单调公式-31-和-32-已冻结) · [公开入口测试](../../test/LeanGeometryTests.lean#L67) · [验收 PR #3](https://github.com/FilSid/LeanGeometry/pull/3)
