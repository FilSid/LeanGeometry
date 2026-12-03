# 第一阶段架构与版本选择

下游使用 `import LeanGeometry` 即可在原命名空间调用 Mathlib 和 Qin 的度量及联络 API。需要更小导入范围的文件可选用单个主题入口。入口集中管理模块选择，上游定理类型、实例或记号的变化仍可能要求修改调用方。[公共入口](../LeanGeometry.lean) · [下游用例](../test/LeanGeometryTests.lean)

## 当前导入图

每行左侧文件通过 `public import` 导入右侧模块。

| 本地模块 | 直接导入 |
| --- | --- |
| `LeanGeometry` | `LeanGeometry.Imports.Riemannian`、`LeanGeometry.Imports.Bundles`、`LeanGeometry.ClosedBall`、`LeanGeometry.Smoke` |
| `LeanGeometry.Imports.Riemannian` | `Mathlib.Geometry.Manifold.Riemannian.Basic`、`QinCompat.Geometry.Metric.Basic` |
| `LeanGeometry.Imports.Bundles` | `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita`、`QinCompat.Geometry.Connection.Trivial` |
| `LeanGeometry.ClosedBall` | `Mathlib.Topology.MetricSpace.Pseudo.Defs` |
| `LeanGeometry.Smoke` | `Mathlib.Data.Int.Init` |

`test/LeanGeometryTests.lean` 仅用普通 `import` 载入根入口与 `Mathlib.Util.AssertNoSorry`。两个主题入口仅重新导出已锁定的上游代码，未声明新定理、instance 或 coercion。原有两个本地声明的路径和类型保持兼容。

## 版本决定

基线取自现有 `work` checkout 的 `dec193a9667f12b12db1bf480d620c8570bd59ee`。修改前工作树干净，逐项盘点包括未跟踪文件。项目有根入口、两个库模块和测试入口；另有 Skills 自带的 `StmtCheckDriver.lean`。这个 checkout 没有 Huisken1990 文件或草稿审计记录。修改前 `lake build --wfail`（1151 jobs）和 `lake test`（1152 jobs）均通过。

| 选择 | 依据 |
| --- | --- |
| 保留 Lean 4.35.0、Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` | 两个 Mathlib 目标已能在原锁调用。既有样例继续走同一公共入口。 |
| Qin 官方 Git `13c41a632efb8fbf93101c8a20f2a9214ab33240` 加仓内 `QinCompat` | 官方锁为 Lean 4.35.0-rc3、Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`。两个叶文件能在本项目的正式版 Lean 编译，但直接导入它们的 `module` 消费者被拒绝。仅迁移这两个叶文件的模块头与可见性，即可在本项目的同一套锁上复用其类型与证明。[原版导入实验](qin-integration.md) · [补丁](../compat/qin/qin-13c41a6-module.patch) |
| 可选库保持候选 | TauCeti 匹配当前锁的 tag 缺四个所查模块，含它们的 nightly 采用另一套 Lean/Mathlib。OpenGA、ShortTime 还有不同 Qin pin 和旧模块问题。Scott 两库各有具体分析端点，当前没有调用者。[版本与目标索引](upstreams.json) |

根 manifest 记录 10 个 Git 依赖（Qin、Mathlib 及 Mathlib 的八个传递包）和一个随 LeanGeometry 交付的仓内包 `QinCompat`。所有模块使用同一套实际解析的 Lean 与 Mathlib。日后调整 pin 时，独立记录来源、版本差异与受影响端点的回归结果。[Lake 配置](../lakefile.toml) · [完整锁文件](../lake-manifest.json)

## Qin 的构建与导入边界

Lake 从官方仓库获取固定 revision。`compat/qin/` 的构建目标 `prepareQin` 校验 HEAD，并用 `git cat-file` 从该提交直接读取 `DifferentialGeometry/Geometry/Metric/Basic.lean` 和 `DifferentialGeometry/Geometry/Connection/Trivial.lean`，把补丁应用到构建目录中的副本，再从 `compat/qin/.lake/build/qin-src/` 编译表中两个 `QinCompat.Geometry.*` 模块。模块名使生成文件与官方文件的路径可区分；原来的数学定义、定理名和证明体均沿用。一次普通的 `lake build --wfail` 会执行整个过程；接口测试由 `lake test` 执行。[仓内兼容包](../compat/qin/) · [版本和实验记录](qin-integration.md)

一个导入闭包中，`DifferentialGeometry.metric_inner_self_nonneg`、`CovariantDerivative.trivial_apply` 及相关定义都只能有一个声明来源。以后引入其他 Qin 模块时，应检查其传递导入：若也载入这两个叶文件的原版或另一份实现，会与已导入的同名声明冲突。可在同一兼容包里迁移所需导入链，或在上游提供一致的模块版后统一切换。Qin 全库及深层 Levi-Civita、曲率或特征类结果仍需各自的端点验证。

## 下一条研究结果放在哪里

叶模块直接导入其所用的较低层模块。根入口汇总公开模块，供项目外的下游与接口测试使用。叶模块反向导入根入口会形成环。

| 工作 | 放置条件与允许的依赖 |
| --- | --- |
| 精选上游声明 | 在 `Imports/` 按主题 `public import` 提供该声明的上游模块，保留原名称。仅证明需要的工具用普通 `import`。 |
| 两库对象或约定之间的转换 | 在 `Compat/` 给出所需的具体映射和一致性证明。引用上游对象或相应主题入口，并在知识图注明源与目标约定。 |
| 跨论文的通用结果 | 上游和本地检索确有缺口后，分别进入 `Riemannian/` 或 `Bundles/`，依赖相关入口和已有桥接。 |
| GMT 或光滑 MCF 的新结果 | `GMT/` 和 `MeanCurvatureFlow/` 各自导入所需通用定理。两者需要互通时，先固定浸入、面积测度或第一变分的具体接口。光滑流可以先开展，characteristic classes 可以独立发展。 |
| 单篇论文的专用结果 | 保留论文原路径、公开名和审计记录，向下依赖通用层。提取共用引理时，在原路径保留公开接口或登记迁移。 |

当前已建立的主题目录是 `LeanGeometry/Imports/`。表中其余目录随首个真实调用创建。默认库的 `LeanGeometry.*` glob 会编译库内子模块；尚有占位证明的草稿放在正式库目录和公共导入链之外。新增可公开使用的模块时，在根入口登记，从 `test/LeanGeometryTests.lean` 写实际调用并加 `assert_no_sorry`。[协作规范](../AGENTS.md) · [测试入口](../test/LeanGeometryTests.lean)

## 检索与验收

从 [.agents/INDEX.md](../.agents/INDEX.md) 的 `lean-workflow` 进入，先在锁定的本地 Mathlib、再在已锁定的其他上游源码中用 `rg` 查找模块和声明，最后查对应版本的在线文档。命中后读定义、用 `#check @声明` 展开参数，必要时 `#print` 看定义体。从根入口编译实际应用，用 `#print axioms` 与 `assert_no_sorry` 核查证明依赖。来源审阅、Lean 编译、公理核查在索引中各有记录；文献定理的确认仍按原有陈述审计流程办理。

在仓库根目录运行以下命令。项目测试通过公共入口消费 API。独立探针可显示两个秦库端点、两个 Mathlib 主题端点及平方根引理的证明依赖。

```sh
lake exe cache get
lake build --wfail
lake test
lake env lean test/LeanGeometryTests.lean
lake env lean --stdin <<'LEAN'
module
import LeanGeometry
#print axioms norm_tangentSpace_vectorSpace
#print axioms CovariantDerivative.torsion_leviCivitaConnection_eq_zero
#print axioms DifferentialGeometry.metric_inner_self_nonneg
#print axioms Real.sq_sqrt
#print axioms CovariantDerivative.trivial_apply
LEAN
python3 .agents/scripts/verify_repository.py
```

详细调用、固定源码链接和各候选的未运行项可在[上游索引](upstreams.json)检索，数学对象与文献的对应见[知识图](knowledge-map.md)。
