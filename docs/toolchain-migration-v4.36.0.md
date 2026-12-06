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

## 迁移前基线

`5ffad9f7ffd68ae53101c82b76265fc7ca5d0a9d`：Lean/Lake 版本核验、Skills 校验、`lake build --wfail`（5,051 jobs）及 `lake test --wfail` 均通过。编译后的根公开入口和非根模块补充扫描得到 4,201 个不同的非内部声明，仅有标准公理。记录了旧版声明名、类型指纹、宇宙参数、所属模块及传递公理。类型指纹只用于检出迁移影响，不能单独证明数学陈述等价。

## 迁移验证

### 依赖与缓存

在官方 v4.36.0 Linux release 上执行 `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update`。根锁含 13 个 Git 版本与两个本地适配包；逐项比对 checkout SHA，Mathlib 与 TauCeti 各自的上游锁与根 manifest 全部匹配。更新时两个本地包各提示无独立 manifest，仍由根锁解析，并未生成第二套依赖。以旧工作区用到且新版本仍存在的 3,900 个 Mathlib 模块作为官方 cache 的下载根，实际下载并解包 4,257 个传递产物。在这个环境中缓存步骤耗时约 38 秒，属于一次实测。

### 兼容修复

- TauCeti 官方版将曲线第一变分移至 `FirstVariation.Basic`。既有 `TauCeti.Manifold.IsFixedEndpointVariation.hasDerivAt_energy` 的声明头及主要几何定义保留，项目主题入口仅调整导入，维持实际调用测试。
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
