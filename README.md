# LeanGeometry

LeanGeometry 是一个 Lean 4 几何分析库，当前重点是平均曲率流（MCF）与几何测度论（GMT）。项目用可复用的几何和分析基础支撑文献定理，也把形式化定理时建立的通用工具回收到基础层。

## 使用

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

### Q 值函数的 Dirichlet 问题

```lean
module

import LeanGeometry.GMT.QValued

#check @LeanGeometry.QValued.dls_interval_dirichlet_of_sobolev
#check @LeanGeometry.QValued.dls_dirichlet_exists
```

- 在有界实区间上，任意 Sobolev 数据都有同迹极小元。极小元的连续代表恰是等速测地线，最小能量为两端匹配距离的平方除以区间长度。
- 在任意正维欧氏空间的有界开集上，`dls_dirichlet_exists` 给出同一**变分迹**类内的极小元。这里要求对每个构型，两个映射到该构型的距离函数之差属于 W¹,²₀。
- 若按实际边界值比较，仍需在一般有界 Lipschitz 域上证明标量平均迹存在性，以及平均零迹函数的紧支光滑逼近。两项前提见[边界值版本](LeanGeometry/GMT/QValued/DLSBoundaryCompactness.lean#L116)。

[区间用例](test/LeanGeometryTests/QValuedInterval.lean) · [单位圆盘上的双值用例](test/LeanGeometryTests/QValuedDirichlet.lean) · [文献范围与勘误](papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md)

## 已形式化的文献结果

- **Huisken (1990)，定理 3.1 与推论 3.2。** 光滑紧致超曲面流的[反向热核单调公式](LeanGeometry/Huisken1990/NativeMonotonicity.lean#L87)和[重标度单调公式](LeanGeometry/Huisken1990/NativeMonotonicity.lean#L116)。[原文](https://doi.org/10.4310/jdg/1214444099) · [论文索引](papers/Huisken1990/README.md)
- **GMT-stack，推论 14.4.4。** 光滑闭浸入平均曲率流在任意空间中心的[终时高斯密度及含初始切片的尺度单调性](LeanGeometry/GMT/MeanCurvatureFlow/InitialGaussianDensity.lean)，允许切向材料速度，终时可以奇异且初时只需单侧正则。[原文](https://aosunmath.github.io/GMT-stack/tag/EDEB2CF33691/) · [来源与范围](papers/GMT-stack/README.md)
- **Ilmanen (1995)，修正版定理 3。** [局部曲率估计](LeanGeometry/Ilmanen1995/SmoothMaterialLocalCurvatureEstimate.lean#L113)将原文式 (10) 的参数修正为 `0 < ε ≤ 1`，保留原常数与相对于开外球的 properness 条件。定理 1、2、4 不在已验收清单。[1995 年预印本](https://arxiv.org/pdf/2601.21133v1) · [论文索引](papers/Ilmanen1995/README.md)
- **De Lellis–Spadaro，Q 值函数。** [选支与 Lipschitz 分解](papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md)、[Rademacher 定理](LeanGeometry/GMT/QValued/DLSRademacher.lean#L137)、[Almgren 双 Lipschitz 嵌入及 Lipschitz 回缩](LeanGeometry/GMT/QValued/DLSGlobalRetraction.lean#L192)、[White 局部等距性质](LeanGeometry/GMT/QValued/DLSWhiteEmbedding.lean#L214)，以及[区间](LeanGeometry/GMT/QValued/DLSIntervalTrace.lean#L123)和[高维变分迹类](LeanGeometry/GMT/QValued/DLSDirichlet.lean#L93)的 Dirichlet 极小元存在性。[原文](https://arxiv.org/abs/0803.0060v4) · Yijie Miao 的贡献 [#6](https://github.com/FilSid/LeanGeometry/pull/6) 和 [#14](https://github.com/FilSid/LeanGeometry/pull/14)

[完整研究进度、原文位置与审计记录](docs/research-progress.md)。

## 可复用的基础

- **黎曼几何和纤维丛：** [黎曼度量与 Levi-Civita 联络](LeanGeometry/Imports/Riemannian.lean)、[联络接口](LeanGeometry/Imports/Bundles.lean)，复用 Mathlib、Qin 与 TauCeti。
- **GMT：** [参数化曲面质量与 Brunn–Minkowski 不等式](LeanGeometry/Imports/GMT.lean)，以及[无序 Q 元组的匹配距离](LeanGeometry/GMT/QValued/Matching.lean)和[内蕴 Sobolev 定义](LeanGeometry/GMT/QValued/Sobolev.lean)。
- **分析：** [高斯 Poincaré 不等式](LeanGeometry/Imports/PDE.lean)等现有分析接口。GMT 后续选题以[孙奥的 GMT-stack](https://github.com/aosunmath/GMT-stack)作参考，优先复用已有结果，不自动引入整库依赖。

[导入图、版本选择和实现边界](docs/architecture.md) · [知识图与上游索引](docs/knowledge-map.md)。

## 验证与贡献

安装 Git、Python 3.11 或更新版本和 Elan，在仓库根目录运行以下命令。第一步按[联合测试](test/LeanGeometryTests/PaperLibSmoke.lean)的导入范围准备 PaperLib，节省磁盘空间。需要完整上游源码时可跳过这一步，由 Lake 检出。

```sh
python3 scripts/prepare_paperlib_checkout.py
lake exe mathlib/cache get
lake build --wfail
lake test --wfail
lake env lean -DwarningAsError=true test/independent/PaperLibImports.lean
```

Mathlib 和 FormalPapers 都提供 `cache`，请用 `mathlib/cache` 指定 Mathlib 的官方缓存。`import LeanGeometry` 不会自动导入 PaperLib。按需使用的七个模块和公理检查见 [PaperLib 接入记录](docs/paperlib-integration.md)。

`#print axioms` 可查看声明的传递公理。入库结果不允许含 `sorryAx` 或未经批准的公理；常规 Mathlib 证明使用 `propext`、`Classical.choice`、`Quot.sound` 或其子集。Lean 通过检查的是代码中的声明，陈述仍须对照原文。

贡献可从可复用的基础引理或独立论文结果开始。每个 PR 应记录来源、准确陈述、公开调用与验证证据；合并前需要通过主库 CI。见[协作规范](AGENTS.md)、[形式化 Skills](.agents/INDEX.md)及[第三方来源及署名](.agents/UPSTREAM.md)。
