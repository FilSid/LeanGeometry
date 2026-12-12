# Lean 4.36.0 工具链迁移

本次变更只迁移基础工具链与既有依赖。PaperLib 接入另走一条建立在本分支上的 PR，不在这里声明复用任何 PaperLib 定理。

| 组件 | 迁移前 | 迁移分支的固定版本 |
| --- | --- | --- |
| Lean | v4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) | v4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` | 官方 v4.36.0 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| TauCeti | `040e460d13a512f97280ca701265d75f71114490` | 官方 v4.36.0 `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` |
| Qin | `13c41a632efb8fbf93101c8a20f2a9214ab33240` | 同一上游提交，由本仓 QinCompat 生成所需模块 |
| OpenGA | `91145620382c5e7d138ebaa77f921b316161b95d` | 同一上游提交，由本仓 OpenGACompat 生成所需模块 |
| EllipticRegularityLean | `1e29da02bcc6e3c2359a5b8e0559e76d02ec4002` | 同一上游提交 |

检查的 Git 分支/标签端点中，Qin、OpenGA、EllipticRegularityLean 均未见固定 v4.36.0 的版本。这个结论限于可见端点，不是对历史提交与未公开分支的穷举。根 manifest 对 Mathlib 和 TauCeti 各解析一份；Qin/OpenGA 的上游仓并未被改写。

## 合入 Q 值 Dirichlet 结果后的迁移

主库 [`5d86204`](https://github.com/FilSid/LeanGeometry/commit/5d862040cdb0365c40831940c58e098a3cabc2b2) 已含 [#14](https://github.com/FilSid/LeanGeometry/pull/14) 的区间和变分迹结果以及 [#15](https://github.com/FilSid/LeanGeometry/pull/15) 的回归测试。下文最初的声明数和构建记录对应这两项合入前的版本。

- [度量紧性](../LeanGeometry/GMT/QValued/DLSMetricCompactness.lean) 使用新版 `UnifIntegrable.add`，去掉多余的指数下界参数。这里和[次临界紧性](../LeanGeometry/GMT/QValued/DLSSubcriticalCompactness.lean)中改用 Mathlib 的 `eNorm` 引理名。
- [距离探针的能量估计](../LeanGeometry/GMT/QValued/DLSProbeGradient.lean) 直接从梯度的 L² 成员资格推出范数平方可积。旧版 TauCeti 的 `W1p.integrable_norm_gradient_sq` 已移除。估计右端仍为 `2 * d + 2 * e`。
- [匹配距离的三角不等式](../LeanGeometry/GMT/QValued/Matching.lean) 原证明能编译，但在 4.36 从编译产物重放 `matchingDist_triangle` 时计算开销过大。先把 `p.trans q` 显式改写为 `q ∘ p`，再对三组标号使用原来的乘积距离三角不等式。声明、距离定义和置换顺序保持不变。
- [依赖检查](../scripts/check_dependency_lock.py) 核对直接 Git 依赖和[上游索引](upstreams.json)中已采用的包，包括经本地兼容包引入的 OpenGA。检查项包括仓库地址、固定提交、`inputRev`、Lean 版本和 Mathlib 提交。上游自己的分支输入与根项目的固定提交分开处理。

### 新基线复核

在独立的 4.36.0 构建目录中，13 个 Git 依赖的实际提交和地址与根锁一致，Mathlib 和 TauCeti 的上游锁也与根锁一致。隔离 4.35 的构建产物后，从 Mathlib 官方缓存解包了 4,296 项产物。对依赖检查脚本做了九次单项变更测试，包含工具链回退、缺包、重名、浮动版本、本地路径错误，以及直接依赖和 OpenGA 的地址或输入版本错误，均按预期失败。

严格构建 `lake build --wfail`（10,886 jobs）、`lake test --wfail`、`lake test`、下列四个独立高斯密度检查及仓库 Skills 校验全部通过。分别从 `LeanGeometry.GMT.QValued` 和 `LeanGeometry` 导入并验证竞争者能量比较、同端点路径零能量及端点反例的 Sobolev 界。逐项检查 Q 值部分 72 个模块的 741 条声明，包括私有和内部声明。沿类型和证明体追踪到 58,316 个不同常量，只出现 `propext`、`Classical.choice`、`Quot.sound` 三项公理。

本环境下 `leanchecker -v LeanGeometry.GMT.QValued` 整批运行时异常退出（状态码 139）。改为每个模块单独启动 Lean 进程，导入 `LeanChecker`，调用相同的 `replayFromImports`。逐一核对退出状态和模块清单，72 个模块均通过内核重放。修订后的 `Matching` 也通过了 `lake env leanchecker -v LeanGeometry.GMT.QValued.Matching`。

对两个版本分别载入全部 702 个库模块，用 `Lean.collectAxioms` 核验传递公理，按声明名去重。4.35 有 4,413 条非内部声明，4.36 常规导入后有 4,412 条。共同声明的所属模块、宇宙参数和公理集逐项相同。差额仍为 `planarCrosscutDomain.eq_def`，按需引用后的类型指纹和公理集均与旧版相同，[迁移测试](../test/LeanGeometryTests/ToolchainMigration.lean)保留了原式调用。

共同声明中有 3,916 项原始类型指纹相同。另逐节点比较编译类型，保留显式、隐式和类型类参数的区别，对集合和有限集合的并交运算及实例、`NNNorm.nnNorm` 的改名作对应，忽略绑定变量的内部命名差异。4,380 项的类型结构一致，剩余 32 项均为编译器生成的 `*.mk.sizeOf_spec`。未发现本库数学陈述新增前提或改变结论。

## 初次迁移基线

`5ffad9f7ffd68ae53101c82b76265fc7ca5d0a9d`：Lean/Lake 版本核验、Skills 校验、`lake build --wfail`（5,051 jobs）及 `lake test --wfail` 均通过。编译后的根公开入口和非根模块补充扫描得到 4,201 个不同的非内部声明，仅有标准公理。记录了旧版声明名、类型指纹、宇宙参数、所属模块及传递公理。类型指纹只用于检出迁移影响，不能单独证明数学陈述等价。

## 初次迁移验证（`eebf8f7`）

### 依赖与缓存

在官方 v4.36.0 Linux release 上执行 `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update`。根锁含 13 个 Git 版本与两个本地适配包；逐项比对 checkout SHA，Mathlib 与 TauCeti 各自的上游锁与根 manifest 全部匹配。更新时两个本地包各提示无独立 manifest，仍由根锁解析，并未生成第二套依赖。以旧工作区用到且新版本仍存在的 3,900 个 Mathlib 模块作为官方 cache 的下载根，实际下载并解包 4,257 个传递产物。在这个环境中缓存步骤耗时约 38 秒，属于一次实测。

### 兼容修复

- TauCeti 官方版将曲线第一变分移至 `FirstVariation.Basic`。`TauCeti.Manifold.IsFixedEndpointVariation.hasDerivAt_energy` 的公式和现有调用保留。新版由 C² 流形实例推出切丛的 C¹ 结构，不再单列旧的 `ContMDiffVectorBundle` 参数。按位置显式传递全部实例的下游调用需要相应调整。
- QinCompat、OpenGACompat 保留原上游 Git pin 和 module 兼容补丁，从原 Git 对象重新生成模块。度量/联络和 varifold 补丁改用 `contMDiffAt_section_iff` 与 `add_apply`。Qin 拓扑补丁另处理强归纳分支标签、列表指标并集、连续映射及局部重写的类型推断，给不能生成原生程序的经典集合定义显式标注 `noncomputable`。
- MaterialBankGerm 的判据沿用 Mathlib 的集合最终相等。Mathlib 4.35 用逐点的隶属命题相等，4.36 用逐点的隶属命题等价；两者互推。迁移测试在实际 setoid 上调用这一对应，而不是仅检查 Lean 名字。
- 本项目的兼容变更限于证明体、导入与经典集合定义的代码生成标注；后者不改变 Lean 中的类型和定义式。以 Mathlib 新别名替换测度求值和求和引理；对部分集合包含关系给出显式类型，避免在投影 `.1`、`.2` 时留下未确定的类型；移除不起作用的否定推送。

### 构建结果

在独立的迁移分支用 Lean 4.36.0 / Lake 5.0.0-src+611c117 完成 `lake build --wfail`（10,310 jobs）、`lake test --wfail` 和 `lake test`。从旧版生成物隔离后重建，修复迭代复用了同版本已经成功编译的产物。测试继续从原公共接口调用度量、联络、变分、GMT、Q 值、Huisken、Ilmanen 和端点密度；未重写这些陈述或增加假设。旧路径库中的预期接口测试保留。

### 公开声明、公理及兼容性

- 旧版编译环境枚举到 4,201 个声明。新版有 4,200 个在常规导入后物化；差的一条是 Lean 自动生成的 `planarCrosscutDomain.eq_def`。新版仍可按原名按需发现并应用，独立导入及完整回归测试都包含实际调用。编译器声明的名称或所属源模块没有其他差异。
- 4,200 个已物化声明的传递公理集逐条对照相同，只含 `propext`、`Classical.choice`、`Quot.sound` 的子集。审计使用 `Lean.collectAxioms`（`#print axioms` 的同一收集器），另对关键声明执行 `#print axioms`。数据来自编译环境，而非 grep 是否出现 `sorry`。
- 原始类型指纹有 3,708 项完全相同。其余 492 项用四种选定的上游拼写转换复核：集合和有限集合新 `max/min` 对应旧 `Union.union/Inter.inter`，`NNNorm.nnNorm` 对应旧 `NNNorm.nnnorm`。460 项经这些确切映射恢复原指纹，余下 32 项都是编译器生成的 `*.mk.sizeOf_spec`，不属于数学陈述。这个检查比较编译表达式的结构；不是以指纹单独取代数学审核。
- 检查源码时，唯一重写的定理陈述拼写把一个局部记号换回同一个集合公式。其余源码变更是证明、导入、非计算标注及局部记号的同义展开。特别检查了冻结的 Huisken 普通/重标度单调性、Ilmanen 修正版定理 3、半开时间域端点高斯密度：原数学陈述与参数、端点及常数均保留。对集合最终相等的底层差别，新增了真实 `MaterialBankGerm` 关系的双向等价测试。形式化进度不因此增加。

复核命令（仓库根目录）：

```sh
lean --version
lake --version
python3 scripts/check_dependency_lock.py
python3 .agents/scripts/verify_repository.py
lake build --wfail
lake test --wfail
lake test
lake env lean -DwarningAsError=true test/independent/GaussianAxioms.lean
lake env lean -DwarningAsError=true test/independent/InitialGaussianAxioms.lean
lake env lean -DwarningAsError=true test/independent/GaussianDensityPublic.lean
lake env lean -DwarningAsError=true test/independent/InitialGaussianPublic.lean
```

下一阶段若引入 PaperLib，应继续使用同一个 Mathlib/TauCeti 锁；它的数学接口桥接与公理审核不属于本 PR。
