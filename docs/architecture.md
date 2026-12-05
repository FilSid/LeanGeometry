# 公共入口与上游依赖

下游可用 `import LeanGeometry` 取得已验证的几何、测度与分析端点，也可只导入一个主题。主题入口公开所需的上游模块，声明保有原名；上游类型或实例的变化仍可能要求调整调用方。[公共入口](../LeanGeometry.lean) · [下游用例](../test/LeanGeometryTests.lean)

## 当前导入图

下表逐项对应 [`LeanGeometry.lean`](../LeanGeometry.lean) 的直接 `public import`。按主题挑选入口不要求导入聚合了全部成果的根模块。

| 入口 | 直接导入或职责 |
| --- | --- |
| `LeanGeometry.Imports.Riemannian` | `Mathlib.Geometry.Manifold.Riemannian.Basic`、`QinCompat.Geometry.Metric.Basic`、`TauCeti.Geometry.Manifold.Riemannian.Induced`、`TauCeti.Geometry.Manifold.Riemannian.FirstVariation` |
| `LeanGeometry.Imports.Bundles` | `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita`、`QinCompat.Geometry.Connection.Trivial` |
| `LeanGeometry.Imports.GMT` | `OpenGACompat.GeometricMeasureTheory.Varifold.Parametrization`、`Ch1Statements.BrunnMinkowski` |
| `LeanGeometry.GMT.QValued` | 无序多值匹配度量、Sobolev 基础及 De Lellis–Spadaro 已形式化结果。使用根工具链；原论文目录保留来源索引。 |
| `LeanGeometry.Imports.PDE` | `PDEFoundation.Analysis.Inequalities.GaussianPoincare.Final` |
| `LeanGeometry.ClosedBall`、`LeanGeometry.Smoke` | 分别导入 `Mathlib.Topology.MetricSpace.Pseudo.Defs`、`Mathlib.Data.Int.Init` |
| `LeanGeometry.MeanCurvatureFlow` | 光滑闭流的高斯单调性、重标度公式及端点密度；见下节的主题接口和来源。 |
| `LeanGeometry.Ilmanen1995.SmoothMaterialLocalCurvatureEstimate` | Ilmanen 修正版定理 3：相对于开外球适当的二维光滑浸入，参数 `0 < ε ≤ 1`。[论文索引](../papers/Ilmanen1995/README.md) |

`Imports/` 中的上游入口只重导出所列模块并提供用法说明；`GMT/QValued/` 与论文模块则包含本库定义和证明。测试用普通 `import` 载入根模块与 `Mathlib.Util.AssertNoSorry`，数学实例按原声明名调用。三库扩展对基线 `e8367c7ddc15fb73f74bdcc9293b9f5e4f796b31` 回归，包括 #2 的 Qin 接口和 #3 的 17 个 Huisken 源文件。

### MCF 的公共入口与依赖

- [`LeanGeometry.MeanCurvatureFlow`](../LeanGeometry/MeanCurvatureFlow.lean) 汇总 `Monotonicity` 与 `Density`；下游可只导入其所需入口，不必导入整库。
- [`Monotonicity`](../LeanGeometry/MeanCurvatureFlow/Monotonicity.lean) 提供原有符号流的中心平移、精确单调及重标度恒等式，并公开一般向量流的导数非正性。两种流的几何假设不同，不假定它们的接口等价。
- [`Density`](../LeanGeometry/MeanCurvatureFlow/Density.lean) 直接重导出半开域的 `InitialGaussianDensity`；该导入链已包含旧有符号流与一般向量流的密度声明，不重复定义。
- [`Gaussian`](../LeanGeometry/MeanCurvatureFlow/Gaussian.lean) 是仅依赖 Mathlib 的公共叶模块，保留热核定义和演算。旧 `LeanGeometry.Huisken1990.Gaussian` 是转发入口，完全限定名不变；其他 Huisken/Ilmanen 路径保持原样。

当前不拆 `ClassicalFlow → AtlasFlow → Monotonicity` 的历史内部依赖；一般向量流沿用 Ilmanen 模块中的向量第一变分。这些是现存的实现依赖，不是新的两套几何定义。旧导入和新入口分别由单独的模块客户端测试，避免根入口掩盖不完整的重导出。

来源追溯：[Huisken (1990)](../papers/Huisken1990/README.md) · [GMT-stack 14.4.4](../papers/GMT-stack/README.md)。

## 版本选择与接入范围

所有目标在 Lean 4.35.0、Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 中编译。根锁含 13 个 Git 包和 2 个仓内相对路径包。原有 Git URL、revision 与 inputRev 全部保留。Qin 改为根项目显式依赖，使 OpenGA 自身所需的旧 Qin 版本与项目已验端点统一解析。[Lake 配置](../lakefile.toml) · [完整锁](../lake-manifest.json)

| 官方库与选定 revision | 上游环境与本项目实际选择 |
| --- | --- |
| Qin `13c41a632efb8fbf93101c8a20f2a9214ab33240` | 原 Lean 4.35.0-rc3。沿用 #2 的两个模块移植，度量与平凡联络样例参加回归。[原版失败与移植实验](qin-integration.md) |
| OpenGA `91145620382c5e7d138ebaa77f921b316161b95d` | 原 Lean 4.33.1。原版参数化模块在同一 Mathlib 下能编译，`module` 消费者直接导入时报 ``cannot import non-`module` OpenGALib.GeometricMeasureTheory.Varifold.Parametrization from `module` ``。目标只传递依赖七个 OpenGA 文件及 Mathlib。构建时从官方 Git 对象提取这七个文件，应用模块与可见性补丁，保留声明、证明及 Apache-2.0 署名。[补丁与构建规则](../compat/openga/) |
| TauCeti `040e460d13a512f97280ca701265d75f71114490` | 官方 `v4.35.0+patch1` 匹配项目的 Lean 和 Mathlib。直接导入诱导度量与曲线能量第一变分。具有外在平均曲率和 varifold 第一变分的 `main-2026-12-02` 用 Lean 4.37.0-rc1；共同前置模块 `TauCeti.Algebra.Star.PartialIsometry` 在本项目实际报缺少 `Mathlib.Algebra.Order.Star.Projection`。高维两个目标另候兼容版本。[版本、缺失路径与实验](upstreams.json) |
| EllipticRegularityLean `1e29da02bcc6e3c2359a5b8e0559e76d02ec4002` | 原 Lean 4.35.0-rc2、Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`。直接使用两项未经修改的原版证明：Brunn–Minkowski 定理，以及高斯 Poincaré 命题 1.21 的完整提供者。Scott 的 A-free-measures 另行登记于候选索引。[上游声明及文献](knowledge-map.md) |

Scott 的高斯 Poincaré 公共入口精确导入 `PDEFoundation.Analysis.Inequalities.GaussianPoincare.Final`，保留原名 `PDE.GaussianPoincare.gaussian_poincare_full`。另行尝试的较宽 `Ch1Statements.GaussianPoincare` 在无关依赖 `PDEFoundation/Geometry/EuclideanBall/Topology.lean:26` 发生类型不匹配。Almgren 频率入口也未通过这套 Mathlib；其中 `PDEFoundation/Sobolev/Cutoff/Profile.lean:179` 的 `HasFDerivAtFilter.div` 缺失。两次失败均不在已选提供者的导入闭包。项目继续沿用 main 的 Lean CI 和 Skills 检查。[高斯估计及数学前提](knowledge-map.md) · [CI](../.github/workflows/lean.yml)

## Qin 的构建与导入边界

Lake 从官方仓库获取固定 revision。`compat/qin/` 的构建目标 `prepareQin` 校验 HEAD，并用 `git cat-file` 从该提交直接读取 `DifferentialGeometry/Geometry/Metric/Basic.lean` 和 `DifferentialGeometry/Geometry/Connection/Trivial.lean`，把补丁应用到构建目录中的副本，再从 `compat/qin/.lake/build/qin-src/` 编译表中两个 `QinCompat.Geometry.*` 模块。模块名使生成文件与官方文件的路径可区分；原来的数学定义、定理名和证明体均沿用。一次普通的 `lake build --wfail` 会执行整个过程；接口测试由 `lake test` 执行。[仓内兼容包](../compat/qin/) · [版本和实验记录](qin-integration.md)

一个导入闭包中，`DifferentialGeometry.metric_inner_self_nonneg`、`CovariantDerivative.trivial_apply` 及相关定义都只能有一个声明来源。以后引入其他 Qin 模块时，应检查其传递导入：若也载入这两个叶文件的原版或另一份实现，会与已导入的同名声明冲突。可在同一兼容包里迁移所需导入链，或在上游提供一致的模块版后统一切换。Qin 全库及深层 Levi-Civita、曲率或特征类结果仍需各自的端点验证。

## 下一条研究结果放在哪里

叶模块直接导入其所用的较低层模块。根入口汇总公开模块，供项目外的下游与接口测试使用。叶模块反向导入根入口会形成环。

| 工作 | 放置条件与允许的依赖 |
| --- | --- |
| 精选上游声明 | 在 `Imports/` 按主题 `public import` 提供该声明的上游模块，保留原名称。仅证明需要的工具用普通 `import`。 |
| 两库对象或约定之间的转换 | 有实际需求时在 `LeanGeometry/Compat/` 写明映射和一致性证明，并在知识图注明两边的约定。仓库根的 `compat/` 只放上游构建兼容规则和补丁，二者不混用。 |
| 跨论文的通用结果 | 上游和本地检索确有缺口后，分别进入 `Riemannian/` 或 `Bundles/`，依赖相关入口和已有桥接。 |
| GMT 或光滑 MCF 的新结果 | `GMT/` 和 `MeanCurvatureFlow/` 各自导入所需通用定理。两者需要互通时，先固定浸入、面积测度或第一变分的具体接口。光滑流可以先开展，characteristic classes 可以独立发展。 |
| 单篇论文的专用结果 | 保留论文原路径、公开名和审计记录，向下依赖通用层。提取共用引理时，在原路径保留公开接口或登记迁移。 |

`LeanGeometry/GMT/QValued/` 是主题化的现成例子；[De Lellis–Spadaro 论文索引](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md) 不另带 Lean 源码、工具链或 Lake 工程。`papers/` 只维护来源、声明和范围索引，另外两篇见 [Huisken](../papers/Huisken1990/README.md) 与 [Ilmanen](../papers/Ilmanen1995/README.md)。保留 `LeanGeometry/Huisken1990/`、`LeanGeometry/Ilmanen1995/` 的已验收路径与名称。待实际出现跨论文调用，再提取相应引理到主题模块，让原入口继续可用；通用模块不反向依赖论文模块。不为将来规划建立空目录。默认库的 `LeanGeometry.*` glob 会编译库内子模块；尚有占位证明的草稿放在正式库目录和公共导入链之外。新增可公开使用的模块时，在根入口登记，从 `test/LeanGeometryTests.lean` 写实际调用并加 `assert_no_sorry`。[协作规范](../AGENTS.md) · [测试入口](../test/LeanGeometryTests.lean)

## 检索与验收

从 [.agents/INDEX.md](../.agents/INDEX.md) 的 `lean-workflow` 进入，先在锁定的本地 Mathlib、再在已锁定的其他上游源码中用 `rg` 查找模块和声明，最后查对应版本的在线文档。命中后读定义、用 `#check @声明` 展开参数，必要时 `#print` 看定义体。从根入口编译实际应用，用 `#print axioms` 与 `assert_no_sorry` 核查证明依赖。来源审阅、Lean 编译、公理核查在索引中各有记录；文献定理的确认仍按原有陈述审计流程办理。

在仓库根目录运行以下命令。公理探针从测试中提取同一份完整声明名单，同时覆盖论文回归、上游端点和测试直接使用的辅助引理。

```sh
lake exe cache get
lake build --wfail
lake test --wfail
lake env lean test/LeanGeometryTests.lean
( printf 'module\nimport LeanGeometry\nimport Mathlib.Util.AssertNoSorry\n'
  sed -n 's/^assert_no_sorry /#print axioms /p' test/LeanGeometryTests.lean
) | lake env lean --stdin
python3 .agents/scripts/verify_repository.py
```

按声明名可查到完整类型、来源、固定版本和验证结果；各接口使用的度量、归一化与尚缺的等价证明按主题记录。[上游索引](upstreams.json) · [知识图](knowledge-map.md)
