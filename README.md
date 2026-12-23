# LeanGeometry

LeanGeometry is a Lean 4 library that aims to make classical geometry a
reusable foundation for new research. Current work focuses on mean curvature
flow and geometric measure theory.

## Start here

**Can a plane disappear at the final time of a Brakke flow?**
Yes. The [endpoint test](test/LeanGeometryTests/BrakkePlane.lean#L13-L22)
allows a positive-dimensional linear hyperplane of multiplicity one
to disappear and rules out the reverse jump.
[Earlier disappearance](papers/GMT-stack/README.md#local-brakke-flow) is possible too.
Browse the [knowledge map](docs/knowledge-map.md) without installing Lean.

**Want to try a proof?** Run the [Gaussian example](examples/starter/README.md)
in a checkout or fork. The [example prompts](examples/starter/README.md#working-with-an-agent)
show how to compare distances, plan a proof or resume a research question.
For exploration, an agent checks just the relevant steps locally.
A final result, agreed delivery or contribution triggers
[formal acceptance](docs/acceptance.md#when-to-start-acceptance), even in a fork.

In your own project, [pin a revision](examples/starter/README.md#use-a-pinned-git-revision-in-a-separate-project)
and choose the smallest import that exposes the results you need.

| Scope | Example |
| --- | --- |
| Library | `import LeanGeometry` |
| Subject | `import LeanGeometry.GMT` |
| Topic | `import LeanGeometry.GMT.QValued.Dirichlet` |
| Individual module | `import LeanGeometry.GMT.QValued.Matching` |

## Long-term vision

We aim to cover differential geometry, geometric analysis, geometric PDEs
and geometric measure theory. We welcome results from papers, preprints,
textbooks and lecture notes, including work in other areas of geometry.
The [roadmap](roadmap/README.md) tracks work on GMT, mean curvature flow
and Brakke flow following [Ao Sun’s GMT-stack](https://github.com/aosunmath/GMT-stack).

We [organize the library by subject](docs/architecture.md). For example,
you can use [Huisken's monotonicity formula](test/LeanGeometryTests/MCFMonotonicityOnly.lean)
through the [mean curvature flow module](LeanGeometry/MeanCurvatureFlow/Monotonicity.lean).
The [paper index](papers/Huisken1990/README.md) connects the declarations
to the theorem and corollary in Huisken's 1990 paper.

Develop proofs in your fork and [contribute related results together](CONTRIBUTING.md).
Every PR to `main` needs a [verification certificate](docs/acceptance.md#before-merging-into-main).
Mathematical claims also need independent review at the submitted revision.

## 使用

**Brakke 流中的超平面能在最后时刻消失吗？** 可以。[端点用例](test/LeanGeometryTests/BrakkePlane.lean#L13-L22)表明，重数为一、过原点的正维超平面可以在最后时刻消失，反向跳跃则不可能。消失时间也可以提前。[重数测试](test/LeanGeometryTests/BrakkeMultiplicity.lean#L121-L127)已将消失结论推广到过原点的正维超平面和任意正整数重数。[平移后的仿射超平面](papers/GMT-stack/README.md#local-brakke-flow)仍待完成。

查已有结论可浏览[数学知识索引](docs/knowledge-map.md)。也可以像[这些例子](examples/starter/README.md#working-with-an-agent)一样，直接用数学语言提问。在个人 fork 中探索猜想时，Agent 只在本地检查相关步骤，说明适用范围和未解决的问题。定稿、交付约定成果或准备向主库贡献时，Agent 会主动[组织验收](docs/acceptance.md#when-to-start-acceptance)。

下游项目使用与本库相同的 [Lean 工具链](lean-toolchain)，在 `lakefile.toml` 中固定一个已验收的 LeanGeometry 提交：

```toml
[[require]]
name = "LeanGeometry"
git = "https://github.com/FilSid/LeanGeometry.git"
rev = "<所用版本的完整提交 SHA>"
```

```lean
import LeanGeometry
```

把 `rev` 换成你所选版本的完整提交 SHA，再运行 `lake update LeanGeometry` 获取固定依赖。也可以只导入所需主题，例如 `LeanGeometry.GMT.QValued` 或 `LeanGeometry.Imports.Riemannian`。调用实例见[公开接口测试](test/LeanGeometryTests.lean)。

### 平均曲率流（MCF）

下面的片段适用于含此主题入口的版本。如果只要单调公式或密度，分别使用 `import LeanGeometry.MeanCurvatureFlow.Monotonicity` 或 `import LeanGeometry.MeanCurvatureFlow.Density`。

```lean
module

import LeanGeometry.MeanCurvatureFlow

#check @LeanGeometry.Huisken1990.SmoothHypersurfaceFlow.gaussianArea_derivative_centered
#check @LeanGeometry.GMT.MeanCurvatureFlow.GeneralInitialFlow.exists_gaussianDensity
```

- **精确的 Huisken 单调公式：** 有全局单位法向的光滑紧致超曲面流，普通流允许任意空间中心；重标度公式单独提供。标量平均曲率 `H` 使用 `H⃗ = −Hν`。
- **一般流的终时密度：** 不要求全局法向，允许切向材料速度。用 `GeneralInitialFlow.of_contMDiffOn` 从半开时间域上的流和初始浸入构造，再调用 `gaussianRatio_le_initialArea` 比较到最大半径。面积按材料原像计重，热核尺度是 `T−t = r²`。一般向量流提供导数非正性，不声称有与有符号流相同的精确积分等式。

[精确单调公式用例](test/LeanGeometryTests/MCFMonotonicityOnly.lean) · [半开时间域用例](test/LeanGeometryTests/MCFDensityOnly.lean) · [导入与兼容说明](docs/architecture.md#mcf-的公共入口与依赖)

### Q 值函数的 Dirichlet 问题与奇异集

```lean
module

import LeanGeometry.GMT.QValued

open LeanGeometry.QValued

#check @dls_theorem_0_8
#check @dls_theorem_0_9
#check @dls_theorem_0_11_all
#check @dls_theorem_0_12
```

- **给定边界值。** 在正维欧氏空间的有界 Lipschitz 开集上，每个 W¹,² 映射都有同迹极小元，能量不超过任何边界迹几乎处处相同的竞争者（[定理 0.8](LeanGeometry/GMT/QValued/DLSTheorem08.lean#L88)）。一般有界开集可用[变分迹版本](LeanGeometry/GMT/QValued/DLSDirichlet.lean#L93)，要求两映射到每个固定构型的距离函数之差属于 W¹,²₀。
- **区间上的精确解。** 在[有界实区间](LeanGeometry/GMT/QValued/DLSIntervalTrace.lean#L123)上，极小元的连续代表恰是[等速测地线](LeanGeometry/GMT/QValued/DLSIntervalMinimizer.lean#L132)，[最小能量](LeanGeometry/GMT/QValued/DLSIntervalMinimizer.lean#L117)为两端匹配距离的平方除以区间长度。
- **内部正则性。** 极小元有局部 Hölder 连续代表。指数只依赖源维数 m 和重数 Q，平面上可取 1/Q（[定理 0.9](LeanGeometry/GMT/QValued/DLSUniformComparison.lean#L124)）。
- **奇异集。** 奇异集在定义域内相对闭。m ≥ 3 时 Hausdorff 维数至多为 m−2。平面上奇点孤立，任意内部紧集只含有限个奇点（[定理 0.11](LeanGeometry/GMT/QValued/DLSSingularAll.lean#L17)、[定理 0.12](LeanGeometry/GMT/QValued/DLSIsolatedCentered.lean#L86)）。

[区间用例](test/LeanGeometryTests/QValuedInterval.lean) · [单位圆盘上的双值用例](test/LeanGeometryTests/QValuedDirichlet.lean) · [综合用例](test/LeanGeometryTests/QValuedIntegration.lean) · [延拓与平面切映射](docs/knowledge-map.md#q-值函数) · [47 项对照、订正与反例](papers/DeLellisSpadaro-QValuedFunctionsRevisited/Checklist.md)

## 已形式化的文献结果

- **Huisken (1990)，定理 3.1 与推论 3.2。** 光滑紧致超曲面流的[反向热核单调公式](LeanGeometry/Huisken1990/NativeMonotonicity.lean#L87)和[重标度单调公式](LeanGeometry/Huisken1990/NativeMonotonicity.lean#L116)。[原文](https://doi.org/10.4310/jdg/1214444099) · [论文索引](papers/Huisken1990/README.md)
- **GMT-stack，推论 14.4.4。** 光滑闭浸入平均曲率流在任意空间中心的[终时高斯密度及含初始切片的尺度单调性](LeanGeometry/GMT/MeanCurvatureFlow/InitialGaussianDensity.lean)，允许切向材料速度，终时可以奇异且初时只需单侧正则。[原文](https://aosunmath.github.io/GMT-stack/tag/EDEB2CF33691/) · [来源与范围](papers/GMT-stack/README.md)
- **Ilmanen (1995)，修正版定理 3。** [局部曲率估计](LeanGeometry/Ilmanen1995/SmoothMaterialLocalCurvatureEstimate.lean#L113)将原文式 (10) 的参数修正为 `0 < ε ≤ 1`，保留原常数与相对于开外球的 properness 条件。定理 1、2、4 不在已验收清单。[1995 年预印本](https://arxiv.org/pdf/2601.21133v1) · [论文索引](papers/Ilmanen1995/README.md)
- **De Lellis–Spadaro，Q 值函数。** 除上述结果外，还包括[选支与分解](papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md)、[Rademacher 定理](LeanGeometry/GMT/QValued/DLSRademacher.lean#L137)、[Almgren 双 Lipschitz 嵌入及 Lipschitz 回缩](LeanGeometry/GMT/QValued/DLSGlobalRetraction.lean#L192)、[White 局部等距性质](LeanGeometry/GMT/QValued/DLSWhiteEmbedding.lean#L214)和[与目标维数无关的 Lipschitz 延拓](LeanGeometry/GMT/QValued/DLSWhitneyExtension.lean#L88)。[原文](https://arxiv.org/abs/0803.0060v4) · Yijie Miao 的贡献 [#6](https://github.com/FilSid/LeanGeometry/pull/6)、[#14](https://github.com/FilSid/LeanGeometry/pull/14)、[#16](https://github.com/FilSid/LeanGeometry/pull/16) · [#15 文档与回归测试](https://github.com/FilSid/LeanGeometry/pull/15)

[研究历史、原文位置与审计记录](docs/research-progress.md)。

## 可复用的基础

- **黎曼几何和纤维丛：** [黎曼度量与 Levi-Civita 联络](LeanGeometry/Imports/Riemannian.lean)、[联络接口](LeanGeometry/Imports/Bundles.lean)，复用 Mathlib、Qin 与 TauCeti。
- **GMT：** [参数化曲面质量与 Brunn–Minkowski 不等式](LeanGeometry/Imports/GMT.lean)，以及[无序 Q 元组的匹配距离](LeanGeometry/GMT/QValued/Matching.lean)和[内蕴 Sobolev 定义](LeanGeometry/GMT/QValued/Sobolev.lean)。
- **分析：** [高斯 Poincaré 不等式](LeanGeometry/Imports/PDE.lean)等现有分析接口。GMT 后续选题以[孙奥的 GMT-stack](https://github.com/aosunmath/GMT-stack)作参考，优先复用已有结果，不自动引入整库依赖。

[导入图、版本选择和实现边界](docs/architecture.md) · [知识图与上游索引](docs/knowledge-map.md)。

## 验证与贡献

首次运行见[入门示例](examples/starter/README.md#try-it-in-a-checkout-or-fork)。修改证明时按影响范围选择[本地检查](docs/agent-feedback.md#choosing-a-check)，全库构建、测试和公理审计命令见 [CI 配置](.github/workflows/lean.yml)。

`import LeanGeometry` 不会自动导入 PaperLib。按需导入、节省磁盘空间的检出方式及 Mathlib 缓存用法见 [PaperLib 接入记录](docs/paperlib-integration.md)。

`#print axioms` 可查看声明的传递公理。入库结果不允许含 `sorryAx` 或未经批准的公理；常规 Mathlib 证明使用 `propext`、`Classical.choice`、`Quot.sound` 或其子集。Lean 通过检查的是代码中的声明，陈述仍须对照原文。

准备好可整合的数学成果后，可按[贡献指南](CONTRIBUTING.md)将相关结果一起提交。所有并入 `main` 的 PR 均需通过 CI 并附有[验证证书](docs/acceptance.md#before-merging-into-main)。数学成果还需提供对应提交的独立忠实性审阅记录。见[协作规范](AGENTS.md)、[形式化 Skills](.agents/INDEX.md)及[第三方来源及署名](.agents/UPSTREAM.md)。
另有独立的 [Tosatti · KAWA 讲义形式化](papers/Tosatti-KAWA/)，使用 Lean 4.36.0。请在子目录中构建，逐项证明状态见[清单](papers/Tosatti-KAWA/docs/Checklist.md)。

## 许可与署名

LeanGeometry 的全部原创贡献均按 [Apache License 2.0](LICENSE) 授权，
包括 Hong-Rui（历史提交亦署名 Huang）和 Yijie Miao 的既有贡献。
请保留作者署名和相应的版权声明。

上游代码和改编材料保留各自的许可与声明，见 [OpenGA](compat/openga/LICENSE)、
[Qin](compat/qin/LICENSE) 及其 [NOTICE](compat/qin/NOTICE)、
[Skills](.agents/LICENSE) 和[第三方说明](.agents/THIRD_PARTY_NOTICES.md)。
论文及引用的数学文本仍依各自的授权使用，包括 GMT-stack 中单独署名的内容。
