# LeanGeometry

LeanGeometry 是一个 Lean 4 几何分析库，当前重点是平均曲率流（MCF）与几何测度论（GMT）。项目用可复用的几何和分析基础支撑文献定理，也把形式化定理时建立的通用工具回收到基础层。

## 使用

下游项目使用与本库相同的 [Lean 工具链](lean-toolchain)，在 `lakefile.toml` 中固定一个已验收的 LeanGeometry 提交：

```toml
[[require]]
name = "LeanGeometry"
git = "https://github.com/FilSid/LeanGeometry.git"
rev = "a1e6fef63598258aa378c1aba322555771125d70"
```

```lean
import LeanGeometry
```

运行 `lake update LeanGeometry` 获取固定依赖。也可以只导入所需主题，例如 `LeanGeometry.GMT.QValued` 或 `LeanGeometry.Imports.Riemannian`。调用实例见[公开接口测试](test/LeanGeometryTests.lean)。

## 已形式化的文献结果

- **Huisken (1990)，定理 3.1 与推论 3.2。** 光滑紧致超曲面流的[反向热核单调公式](LeanGeometry/Huisken1990/NativeMonotonicity.lean#L87)和[重标度单调公式](LeanGeometry/Huisken1990/NativeMonotonicity.lean#L116)。[原文](https://doi.org/10.4310/jdg/1214444099) · [论文索引](papers/Huisken1990/README.md)
- **GMT-stack，推论 14.4.4。** 光滑闭浸入平均曲率流在任意空间中心的[终时高斯密度及含初始切片的尺度单调性](LeanGeometry/GMT/MeanCurvatureFlow/InitialGaussianDensity.lean)，允许切向材料速度，终时可以奇异且初时只需单侧正则。[原文](https://aosunmath.github.io/GMT-stack/tag/EDEB2CF33691/) · [来源与范围](papers/GMT-stack/README.md)
- **Ilmanen (1995)，修正版定理 3。** [局部曲率估计](LeanGeometry/Ilmanen1995/SmoothMaterialLocalCurvatureEstimate.lean#L113)将原文式 (10) 的参数修正为 `0 < ε ≤ 1`，保留原常数与相对于开外球的 properness 条件。定理 1、2、4 不在已验收清单。[1995 年预印本](https://arxiv.org/pdf/2601.21133v1) · [论文索引](papers/Ilmanen1995/README.md)
- **De Lellis–Spadaro，Q 值函数。** [可测选支、区间 Sobolev 选支和 Lipschitz 分解](papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md)；[Rademacher 定理](LeanGeometry/GMT/QValued/DLSRademacher.lean#L137)、[Almgren 双 Lipschitz 嵌入及 Lipschitz 回缩](LeanGeometry/GMT/QValued/DLSGlobalRetraction.lean#L192)、[White 局部等距性质](LeanGeometry/GMT/QValued/DLSWhiteEmbedding.lean#L214)。范围和勘误见论文索引，不代表整篇论文已形式化。[原文](https://arxiv.org/abs/0803.0060v4) · [Yijie Miao 的原始贡献](https://github.com/FilSid/LeanGeometry/pull/6)

[完整研究进度、原文位置与审计记录](docs/research-progress.md)。

## 可复用的基础

- **黎曼几何和纤维丛：** [黎曼度量与 Levi-Civita 联络](LeanGeometry/Imports/Riemannian.lean)、[联络接口](LeanGeometry/Imports/Bundles.lean)，复用 Mathlib、Qin 与 TauCeti。
- **GMT：** [参数化曲面质量与 Brunn–Minkowski 不等式](LeanGeometry/Imports/GMT.lean)，以及[无序 Q 元组的匹配距离](LeanGeometry/GMT/QValued/Matching.lean)和[内蕴 Sobolev 定义](LeanGeometry/GMT/QValued/Sobolev.lean)。
- **分析：** [高斯 Poincaré 不等式](LeanGeometry/Imports/PDE.lean)等现有分析接口。GMT 后续选题以[孙奥的 GMT-stack](https://github.com/aosunmath/GMT-stack)作参考，优先复用已有结果，不自动引入整库依赖。

[导入图、版本选择和实现边界](docs/architecture.md) · [知识图与上游索引](docs/knowledge-map.md)。

## 验证与贡献

安装 Git、Python 3 和 Elan，在仓库根目录运行：

```sh
lake exe cache get
lake build --wfail
lake test --wfail
```

`#print axioms` 可查看声明的传递公理。入库结果不允许含 `sorryAx` 或未经批准的公理；常规 Mathlib 证明使用 `propext`、`Classical.choice`、`Quot.sound` 或其子集。Lean 通过检查的是代码中的声明，陈述仍须对照原文。

贡献可从可复用的基础引理或独立论文结果开始。每个 PR 应记录来源、准确陈述、公开调用与验证证据；合并前需要通过主库 CI。见[协作规范](AGENTS.md)、[形式化 Skills](.agents/INDEX.md)及[第三方来源及署名](.agents/UPSTREAM.md)。
