# 公共入口与上游依赖

下游可用 `import LeanGeometry` 取得已验证的几何、测度与分析端点，也可只导入一个主题。主题入口公开所需的上游模块，声明保有原名；上游类型或实例的变化仍可能要求调整调用方。[公共入口](../LeanGeometry.lean) · [下游用例](../test/LeanGeometryTests.lean)

## 当前导入图

下表逐项对应 [`LeanGeometry.lean`](../LeanGeometry.lean) 的直接 `public import`。按主题挑选入口不要求导入聚合了全部成果的根模块。

| 入口 | 直接导入或职责 |
| --- | --- |
| `LeanGeometry.Imports.Riemannian` | `Mathlib.Geometry.Manifold.Riemannian.Basic`、`QinCompat.Geometry.Metric.Basic`、`TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic`、`TauCeti.Geometry.Manifold.Riemannian.Induced` |
| `LeanGeometry.Imports.Bundles` | `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita`、`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial`、`Mathlib.Geometry.Manifold.ContMDiffMFDeriv` |
| `LeanGeometry.Imports.GMT` | `Ch1Statements.BrunnMinkowski`、`OpenGACompat.GeometricMeasureTheory.Varifold.Parametrization` |
| `LeanGeometry.GMT.QValued` | 匹配度量、Lipschitz 延拓、Sobolev 迹、Dirichlet 极小元、内部正则性和奇异集。[声明与范围](knowledge-map.md#q-值函数) |
| `LeanGeometry.Imports.PDE` | `PDEFoundation.Analysis.Inequalities.GaussianPoincare.Final` |
| `LeanGeometry.ClosedBall`、`LeanGeometry.Smoke` | 分别导入 `Mathlib.Topology.MetricSpace.Pseudo.Defs`、`Mathlib.Data.Int.Init` |
| `LeanGeometry.MeanCurvatureFlow` | 光滑闭流的高斯单调性、重标度公式及端点密度；见下节的主题接口和来源。 |
| `LeanGeometry.Ilmanen1995.SmoothMaterialLocalCurvatureEstimate` | Ilmanen 修正版定理 3：相对于开外球适当的二维光滑浸入，参数 `0 < ε ≤ 1`。[论文索引](../papers/Ilmanen1995/README.md) |

`Imports/` 各入口公开上游声明。[Bundles](../LeanGeometry/Imports/Bundles.lean) 还提供平凡联络的通用光滑性实例。`GMT/QValued/` 与论文模块包含本库定义和证明。早期三库扩展以 `e8367c7ddc15fb73f74bdcc9293b9f5e4f796b31` 为回归基线，覆盖 #2 的 Qin 接口和 #3 的 17 个 Huisken 源文件。

根入口不重导出 PaperLib。[联合测试](../test/LeanGeometryTests/PaperLibSmoke.lean) 在 `import LeanGeometry` 之外显式导入 7 个 PaperLib 模块，检查 10 条上游声明、平凡联络的定义来源及相关公理。下游按需导入相应模块，详见 [PaperLib 接入与审计](paperlib-integration.md)。

### MCF 的公共入口与依赖

- [`LeanGeometry.MeanCurvatureFlow`](../LeanGeometry/MeanCurvatureFlow.lean) 汇总 `Monotonicity` 与 `Density`；下游可只导入其所需入口，不必导入整库。
- [`Monotonicity`](../LeanGeometry/MeanCurvatureFlow/Monotonicity.lean) 提供原有符号流的中心平移、精确单调及重标度恒等式，并公开一般向量流的导数非正性。两种流的几何假设不同，不假定它们的接口等价。
- [`Density`](../LeanGeometry/MeanCurvatureFlow/Density.lean) 直接重导出半开域的 `InitialGaussianDensity`；该导入链已包含旧有符号流与一般向量流的密度声明，不重复定义。
- [`Gaussian`](../LeanGeometry/MeanCurvatureFlow/Gaussian.lean) 是仅依赖 Mathlib 的公共叶模块，保留热核定义和演算。旧 `LeanGeometry.Huisken1990.Gaussian` 是转发入口，完全限定名不变；其他 Huisken/Ilmanen 路径保持原样。

当前不拆 `ClassicalFlow → AtlasFlow → Monotonicity` 的历史内部依赖；一般向量流沿用 Ilmanen 模块中的向量第一变分。这些是现存的实现依赖，不是新的两套几何定义。旧导入和新入口分别由单独的模块客户端测试，避免根入口掩盖不完整的重导出。

来源追溯：[Huisken (1990)](../papers/Huisken1990/README.md) · [GMT-stack 14.4.4](../papers/GMT-stack/README.md)。

### Q 值函数的公共入口与依赖

[`LeanGeometry.GMT.QValued`](../LeanGeometry/GMT/QValued.lean) 汇总 `LeanGeometry.QValued` 命名空间中的声明。单独使用[匹配距离](../LeanGeometry/GMT/QValued/Matching.lean)或[内蕴 Sobolev 定义](../LeanGeometry/GMT/QValued/Sobolev.lean)时可直接导入对应叶模块。需要在 `Sym E Q` 上使用匹配度量时，在本地启用 `attribute [local instance] LeanGeometry.QValued.matchingMetric`。

- **边界迹。** 在有界 Lipschitz 开集上，实值 W¹,² 函数具有[标量平均迹](../LeanGeometry/GMT/QValued/DLSSobolevTrace.lean#L68-L76)，零迹函数可由[紧支光滑函数逼近](../LeanGeometry/GMT/QValued/DLSSobolevTrace.lean#L54-L64)。[定理 0.8](../LeanGeometry/GMT/QValued/DLSTheorem08.lean#L88-L97)通过 [`sameTrace_iff`](../LeanGeometry/GMT/QValued/DLSTheorem08.lean#L42-L46) 把变分迹比较转为边界迹比较。重建边界映射时，[`dls_boundary_reconstruction`](../LeanGeometry/GMT/QValued/DLSBoundaryReconstruction.lean#L99) 保留原 L² 参数顺序，一般 Lᵖ 版本使用 [`dls_boundary_reconstruction_all`](../LeanGeometry/GMT/QValued/DLSBoundaryReconstruction.lean#L69)。
- **从正则性到奇异集。** [统一能量比较](../LeanGeometry/GMT/QValued/DLSUniformComparison.lean)给出局部 Hölder 代表。[奇异集维数估计](../LeanGeometry/GMT/QValued/DLSSingularInduction.lean)用满重集估计和局部分裂对 Q 归纳。[平面孤立性](../LeanGeometry/GMT/QValued/DLSIsolatedCentered.lean)另用齐次分类与切映射唯一性。

[综合调用](../test/LeanGeometryTests/QValuedIntegration.lean)随常规测试运行。独立检查分为三项。[DLSMain](../test/independent/DLSMain.lean) 从根入口按预期类型调用引言的五项结果，[QValuedAxioms](../test/independent/QValuedAxioms.lean) 遍历 Q 值模块的公开和私有声明，[DLSIntrinsic](../test/independent/DLSIntrinsic.lean) 追踪第 4 章和勘误所选证明的依赖，以定理 2.4 检验能否识别嵌入的使用。

## 版本选择与接入范围

项目使用 [Lean 4.36.0](../lean-toolchain)。[根锁](../lake-manifest.json) 共 18 项，含 16 个 Git 包和 2 个仓内相对路径包。Mathlib 固定在 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。[Lake 配置](../lakefile.toml) 直接固定 Qin，统一解析 OpenGA 与 QinCompat 所需的版本。PaperLib 接入时新增 `FormalPapers` 及其传递依赖 `cslib`、`«cslib-frontier»`。迁移前的 Lean 4.35.0 与 Mathlib `56a00585` 基线、依赖变更和回归检查见[迁移记录](toolchain-migration-v4.36.0.md)。

| 官方库与选定 revision | 上游环境与本项目实际选择 |
| --- | --- |
| Qin `13c41a632efb8fbf93101c8a20f2a9214ab33240` | 上游使用 Lean 4.35.0-rc3。QinCompat 提供度量、Euler 特征与简单多边形三角剖分所需模块。平凡联络的通用光滑性证明由本库从 Qin 适配。[原版实验与适配范围](qin-integration.md) |
| OpenGA `91145620382c5e7d138ebaa77f921b316161b95d` | 上游使用 Lean 4.33.1。OpenGACompat 从固定提交提取参数化 varifold 及其 6 个依赖文件，调整模块头、导入路径与可见性，并将证明中的 `Measure.add_apply` 换为 `add_apply`。保留数学声明与 Apache-2.0 署名。[补丁](../compat/openga/openga-9114562-module.patch) · [构建规则](../compat/openga/lakefile.lean) |
| TauCeti `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` | 官方标签 `v4.36.0` 与根项目使用相同的 Lean 及 Mathlib。直接导入诱导度量、`FirstVariation.Basic` 的曲线能量第一变分和平凡丛联络。根入口未引入 TauCeti 的外在平均曲率或 varifold 第一变分。[上游版本记录](upstreams.json) |
| EllipticRegularityLean `1e29da02bcc6e3c2359a5b8e0559e76d02ec4002` | 原 Lean 4.35.0-rc2、Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`。直接使用两项未经修改的原版证明：Brunn–Minkowski 定理，以及高斯 Poincaré 命题 1.21 的完整提供者。Scott 的 A-free-measures 另行登记于候选索引。[上游声明及文献](knowledge-map.md) |
| FormalPapers `91adefe6461210c45db016e24d90cbff62062886` | 与根项目共用 Lean 4.36.0、Mathlib 和 TauCeti。测试直接使用 PaperLib 的投影 Grassmannian、varifold、Brakke 流、光滑平均曲率流、子流形第一变分、单调性与第二基本形式模块。[接入边界与公理审计](paperlib-integration.md) |

Scott 的高斯 Poincaré 公共入口直接导入 `PDEFoundation.Analysis.Inequalities.GaussianPoincare.Final`，保留原名 `PDE.GaussianPoincare.gaussian_poincare_full`。[高斯估计及数学前提](knowledge-map.md) · [CI](../.github/workflows/lean.yml)

**历史兼容性实验（Lean 4.35.0）。** 当时使用 TauCeti `v4.35.0+patch1`（`040e460d`）。另测 `main-2026-12-02` 时，`TauCeti.Algebra.Star.PartialIsometry` 缺少 `Mathlib.Algebra.Order.Star.Projection`。OpenGA 的原版参数化模块可以编译，但无法直接被 `module` 文件导入。Scott 的 `Ch1Statements.GaussianPoincare` 和 Almgren 频率入口分别在 `EuclideanBall/Topology.lean:26` 和 `Cutoff/Profile.lean:179` 失败。这些实验仅说明当时的选型依据，详见[上游索引](upstreams.json)。

## Qin 的构建与导入边界

Lake 从官方仓库获取固定提交。`prepareQin` 调用[生成器](../compat/qin/prepare.py) 校验 HEAD，用 `git cat-file` 读取度量叶模块及 Euler 特征、三角剖分所需的传递依赖，再应用三份补丁。[构建规则](../compat/qin/lakefile.lean) 将结果写入 `compat/qin/.lake/build/qin-src/`。三个入口分别为 `QinCompat.Geometry.Metric.Basic`、`QinCompat.Topology.SimplicialComplex.GeometricEulerCharacteristic` 和 `QinCompat.External.ClassificationOfSurfaces.PrePolygonTriangulation`。[版本和实验记录](qin-integration.md)

[Riemannian](../LeanGeometry/Imports/Riemannian.lean) 公开导入度量模块。Ilmanen 证明也用到 Qin 的拓扑结果。[MaterialSimplicialEuler](../LeanGeometry/Ilmanen1995/MaterialSimplicialEuler.lean) 用普通 `import` 引入 Euler 特征，[InscribedPolygonInsideComplex](../LeanGeometry/Ilmanen1995/InscribedPolygonInsideComplex.lean) 用 `public import` 引入三角剖分。

此前 `QinCompat.Geometry.Connection.Trivial` 与 PaperLib 间接导入的 TauCeti 模块都会声明同名平凡联络。接入 PaperLib 后，生成器停用旧联络模块。`CovariantDerivative.trivial` 与 `CovariantDerivative.trivial_apply` 统一由 TauCeti 提供。原调用 `CovariantDerivative.trivial I M F` 现写为 `CovariantDerivative.trivial (I := I) (M := M) F`。

TauCeti 为实数域上的 `C²` 流形提供光滑性实例。[Bundles](../LeanGeometry/Imports/Bundles.lean) 从 Qin 适配的 `CovariantDerivative.trivial_contMDiff` 则适用于任意非平凡赋范域、`[IsManifold I 1 M]` 和任意阶 `n : ℕ∞ω`。该实例以优先级 900 补充上游实例，证明使用 `contMDiffAt_section_iff`。[下游用例](../test/LeanGeometryTests.lean) 分别检查联络求值和一般情形的实例推断。

普通 Lean 文件还会载入间接依赖中的私有声明。[标准单纯形的两个 Qin 实例](qin-integration.md)使用独立名称，与 TauCeti 一同载入时优先采用上游的实例。后续引入其他 Qin 模块时，仍须检查其传递依赖，避免把旧联络或另一份度量实现重新带入。Qin 全库及深层 Levi-Civita、曲率或特征类结果仍需各自的端点验证。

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

在仓库根目录运行以下命令。CI 用[稀疏检出脚本](../scripts/prepare_paperlib_checkout.py) 准备测试需要的 PaperLib 源码，本地也可跳过该步，由 Lake 完整检出。Mathlib 和 FormalPapers 都提供名为 `cache` 的可执行文件，获取官方 Mathlib 缓存时须指定 `mathlib/cache`。

根入口的公理检查从测试中提取 `assert_no_sorry` 对应的声明。单独运行 `PaperLibSmoke.lean` 会打印联合测试的公理，并检查 10 条上游声明及 3 条联络声明的公理是否限于 `propext`、`Classical.choice` 和 `Quot.sound`。

```sh
python3 scripts/check_dependency_lock.py
python3 scripts/prepare_paperlib_checkout.py
lake exe mathlib/cache get
lake build --wfail
lake test --wfail
lake env lean -DwarningAsError=true test/independent/PaperLibImports.lean
lake env lean -DwarningAsError=true test/independent/DLSMain.lean
lake env lean -DwarningAsError=true test/independent/QValuedAxioms.lean
lake env lean -DwarningAsError=true test/independent/DLSIntrinsic.lean
lake env lean test/LeanGeometryTests.lean
lake env lean test/LeanGeometryTests/PaperLibSmoke.lean
( printf 'module\nimport LeanGeometry\nimport Mathlib.Util.AssertNoSorry\n'
  for file in test/LeanGeometryTests.lean test/LeanGeometryTests/*.lean
  do
    [ "$file" = test/LeanGeometryTests/PaperLibSmoke.lean ] && continue
    sed -n 's/^assert_no_sorry /#print axioms /p' "$file"
  done
) | lake env lean --stdin
python3 .agents/scripts/verify_repository.py
```

按声明名可查到完整类型、来源、固定版本和验证结果；各接口使用的度量、归一化与尚缺的等价证明按主题记录。[上游索引](upstreams.json) · [知识图](knowledge-map.md)
