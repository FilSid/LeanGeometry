# PaperLib 原生接入与首批审计

初次接入基于 [工具链迁移 PR #12](https://github.com/FilSid/LeanGeometry/pull/12) 的
`eebf8f75653b4b01358e90c4f026ad16ba46bd18`。本次复核基于合入 #12、#14、#15 后的
[`main` 提交 `892ba9c`](https://github.com/FilSid/LeanGeometry/commit/892ba9c3b8698e59377254e2e1216aedaab64ea3)。通过 Lake Git 依赖
`FormalPapers` 使用 Google DeepMind 的 [PaperLib](https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886/PaperLib)，
不 fork、不搬运 PaperLib 源码。LeanGeometry 保留根入口、主题模块、已证明的文献结果与现有 Skills。
根入口不重导出 PaperLib；联合使用时显式导入所需上游模块。本阶段不新增文献定理。

## 依赖与复现

升级时先核对[七个入口及实际调用](../test/LeanGeometryTests/PaperLibSmoke.lean)。
主库还直接导入 `MinimalSurface.SubmanifoldMeanCurvature` 和
`Geometric.VarifoldExcess`。[检出脚本](../scripts/prepare_paperlib_checkout.py)用锁定版本的 Lean 解析主库、测试、独立客户端和入门示例的导入头，再按层解析上游 Git 对象。
即使上游不再间接导入这两个模块，仍会按本库实际需要检出它们。
更换锁时应以所有实际调用为准，重新核对九条路径及稀疏检出范围。
可在上游使用 `git --no-lazy-fetch ls-tree -r --name-only <rev> -- PaperLib`
检查已在本机的树。部分克隆缺少 Git 对象时，先在单独目录获取候选提交，
再判断路径是否存在，避免按文件逐次触发下载。
PaperLib 在 [4.36 期间精简公开导出](https://github.com/google-deepmind/formal-papers/commit/658b2fbcb57f796710fef90180ea45e5f169d282)，
[4.37 的公开版本](https://github.com/google-deepmind/formal-papers/tree/7f25530861ff70bbdf0eaaf1e2710275dd63c378/PaperLib/Geometry)
已缺少 `BrakkeFlow.IntegralBrakkeFlow`、`GeometricFlow.MeanCurvatureFlows` 和
`Riemannian.SubmanifoldVariation.FirstVariation`。当前锁定版本仍提供三者。
检出和锁检查按仓库地址找到直接依赖，并核对精确版本。检索不到模块时，
先用 `git grep` 在该依赖的锁定提交中查找，稀疏检出可能没有展开它。
对已导入的声明，用 Beam 的定义跳转或 `Lean.findModuleOf?` 确认所属模块，
用 `lake --json --no-build query +模块名:lean` 定位源码，再单独导入并验证原调用，尤其核对时间端点。

[平均曲率接口](../LeanGeometry/Compat/Immersion/MeanCurvature.lean)将同一标架上的对角和
与平均互换，包含零维情形。按原文选用约定。迁移到另一套第二基本形式时，
还要对照度量、法向投影、符号和变分范围。

- Lean 4.36.0，编译器 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`；Lake `5.0.0-src+611c117`。
- 新增 `FormalPapers = 91adefe6461210c45db016e24d90cbff62062886`，
  传递依赖 `cslib = 22b39634cb3dc80d829683ad1f65c5680b722309`、
  `«cslib-frontier» = 3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c`。
- 原有 15 个锁项不变，共 18 个；Mathlib 和 TauCeti 各只保留一份，分别为
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 和 `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`。
- CI 使用可选的 Git sparse checkout，从九个直接入口递归取 48 个原始模块；Lake 仍读取原生依赖和固定 manifest。
  脚本不覆盖已经存在的 checkout。需要导入更多上游模块时可使用完整 checkout，或在已有稀疏检出中展开缺少的模块。
  该工具是磁盘优化，不改变已编译模块，不是独立包或源码镜像。

```sh
python3 scripts/check_dependency_lock.py
lean --version
lake --version
python3 scripts/prepare_paperlib_checkout.py # 可选，空间充足时可由 Lake 检出完整依赖
lake exe mathlib/cache get
lake build --wfail
lake test --wfail
lake test
lake env lean -DwarningAsError=true test/independent/PaperLibImports.lean
```

两个上游包都发布了名为 `cache` 的 executable；`lake exe cache --help` 在此依赖图中
实测选中 FormalPapers 的全库缓存工具。用显式 `mathlib/cache` 取得官方 Mathlib 缓存，
避免给本次 48 模块探针下载整库。
实测定向命令 `lake exe mathlib/cache get Mathlib.Analysis.Calculus.Gradient.Basic` 从官方端点补取并解包 1 项，复用 2,518 项已有缓存。

## 上游缩减公开范围时

优先在候选提交及其锁定的 Tau Ceti、Mathlib 中找等价定理。
从[原有联合测试](../test/LeanGeometryTests/PaperLibSmoke.lean)逐项提取窄导入调用，区分下列数学要求。

| 旧入口 | 需要保留的调用 | 在所查新树中缺失的旧模块数（含入口） |
|---|---|---:|
| `IntegralBrakkeFlow` | 从 `I` 限制到 `J ⊆ I`，保留时间量词和整性 | 3 |
| `MeanCurvatureFlows` | 收缩球只在消失时刻之前演化，半径满足 `r² = R² − 2nt` | 8 |
| `SubmanifoldVariation.FirstVariation` | 一般变分下诱导总体积的导数，保留积分前负号 | 1 |

对照当前锁与 [4.36 精简后的提交](https://github.com/google-deepmind/formal-papers/tree/a3e4347d2b7bb56d2ce731b661b1faa28e080304)
及 [4.37 提交](https://github.com/google-deepmind/formal-papers/tree/147a587fa6107c25dde3dc9ec88d9af9872530c8)，
三个旧导入闭包中缺失的文件互不重叠。这是恢复完整旧模块所需的集合，单条定理可能只涉及其中一部分。

复现实验时，在独立目录对候选树和旧锁逐路径取差集，先核对完整 Git 树和文件对象。
只对确认已缺失的文件用 `git archive <旧锁> -- <路径…>` 导出到空目录，保留来源和许可。
合并到候选副本时保留所有仍存在的新文件，重新解析导入并核对依赖锁。
用新构建目录严格编译，排除旧 PaperLib 及旧调用者的产物，重验兼容层、独立导入、实际调用和传递公理。
该方法仅用于迁移研究。日常稀疏检出仍然只认一个锁，缺失入口即报错。

4.36 的副本用 36 个候选模块加 12 个旧模块通过了上述核对。

4.37 的包名已变为 `PaperLib`。在上述 `147a587` 的独立副本中保留 36 个新模块，
恢复 12 个旧模块，其中 11 个需要改动。只换导入路径仍无法通过。试编时直接采用
Tau Ceti 4.37 的 [Jacobi 场初值存在定理](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Geometry/Manifold/Riemannian/Jacobi/Existence.lean#L101)
和[双线性映射的迹公式](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Analysis/InnerProductSpace/Trace/Basic.lean#L105)，
用逐点的诱导度量等式提供联络公式需要的邻域等式，保留一般变分。
三个原调用均通过。反转时间包含、加入消失时刻、删去积分前负号时，原证明分别失败。
将联合测试的根导入收窄到 `LeanGeometry.Imports.Bundles` 后，声明来源和公理检查也通过。
此项试编未覆盖 4.37 的完整根入口。

另需复查[平均曲率转换的原始客户端](../test/LeanGeometryTests/ImmersionMeanCurvature.lean)。
4.37 下，私有导入引入的 `IsManifold.one_of_two` 可能只在定义端可用。
零维分支直接用 `tangentSpaceCastModel` 的线性等价计算维数，避免额外导出实例。
该写法在 4.36 和 4.37 均通过原测试。

找到新路径后仍须逐项验证数学内容。只有新接口能承接原有调用及全部适用条件时，才移除对应的旧依赖。
正式切换依赖仍需独立验收。

## 范围与储存测量

固定上游有 168,082 个 Git blob，总逻辑数据 5,297,518,517 字节；本地浅克隆 pack 约
1.1 GiB。完整 checkout 在受限盘上出现 ENOSPC；可选 sparse checkout materialize 的
PaperLib 源文件为 3.0 MiB，保留完整浅克隆 Git 对象。正式构建不依赖论文年度分仓。

48 个 PaperLib 文件是本次 Git checkout 范围，不是完整 Lean 导入闭包。按源码 import
头统计并用 Lean 编译环境复核，七个入口合计还触及 4,423 个 Mathlib 和 1,302 个 TauCeti 模块，
锁中的 cslib 和 cslib-frontier 未出现在这批几何入口的源码导入链。
冷构建的大头在这些前置。例如光滑 MCF 入口经带边界浸入和拓扑边界不变性，
会导入 TauCeti 的奇异同调实现。本库默认入口不引入这一整条链。

PaperLib [官方缓存模块索引](https://storage.googleapis.com/formal-papers-cache/modules/google-deepmind/formal-papers/tc/leanprover--lean4---v4.36.0/91adefe6461210c45db016e24d90cbff62062886.jsonl.gz)
和 revision manifest 对精确 SHA 均返回 200（约 6.1 MB、5.1 MB）；索引记录 84,019 个模块。
只请求本次 48 个模块对应的 artifacts，与 revision 映射交叉核对，SHA-256 全部匹配。
冷网络下载 8,140,614 字节，25.2 秒；在隔离目录展开得到 48 个 `.olean`，
全部展开产物为 176 MiB，展开约 0.36 秒。不将整库缓存设成 CI 前置条件。
明确区分本地从源码构建的时间与可下载缓存的测量。

## 七个原生模块与形状检查

测试链接见 [PaperLibSmoke.lean](../test/LeanGeometryTests/PaperLibSmoke.lean)。
每个候选按实际声明的对象与假设调用，不以中间步骤假设冒充同名数学结论。

1. **`MeasureTheory.Geometric.ProjectionGrassmannian`：可直接使用。**
   `isCompact_projectionGrassmannian` 是有限维实内积空间中秩为 k 的正交投影集紧性；
   它以有界线性端同态为载体，不是对已有 OpenGA Grassmannian 的可直接改写。
2. **`MeasureTheory.Geometric.Varifold`：上游 API 可直接用，接到既有库需转换。**
   `IsVarifoldOn.varifoldWeight_eq_map_fst` 用集中条件把限制后的权重化成位置投影。
   OpenGA 用位置与 `Grassmannian E k` 的积及正则测度结构；PaperLib 用位置与线性端同态的积，
   再要求集中在投影 Grassmannian 上。桥接必须核对两个切平面载体的 Borel 映射、
   推前测度、局部有限性及权重相容，不能只换名称。
3. **`Geometry.BrakkeFlow.IntegralBrakkeFlow`：密度工具可直接用，流定义须独立核对。**
   零测度流密度为零，积分 Brakke 流可限制到子时间集；尺度比的极限引理以尺度比单调为显式前提，结论在 `ENNReal`。
   它不从 Brakke 不等式导出单调性或有限性；不能替换库内光滑流有限端点密度定理。
   尚未审核与外部文献中 a.e. 时间切片、局部曲率能量条件以及端点 Brakke 不等式的等价性。
4. **`Geometry.GeometricFlow.MeanCurvatureFlows`：缩球算例可直接用，流接口需转换。**
   灭绝时刻以前、任意满足维数假设的欧氏环境中，半径函数为平方根的参数族解完整的速度方程。
   上游 `IsSmoothMeanCurvatureFlowOn` 要求整个材料速度等于诱导平均曲率向量；
   LeanGeometry 的向量法向速度接口允许切向重参数化。随时间转动的球面参数化说明
   不能在同一参数化下把后者直接换成前者。
5. **`Geometry.Riemannian.SubmanifoldVariation.FirstVariation`：可直接用无权体积公式。**
   本次调用的 `hasDerivAt_inducedTotalVolume_univ` 要求源流形紧致、Hausdorff 且无边界，目标为有限维实内积空间。浸入族在全实时间与空间变量上联合光滑，每一时刻的切片都是浸入。诱导体积的导数等于速度与诱导平均曲率向量的内积积分取负。
   对照有向标量 H 时需显式核对法向和符号约定。它没有高斯权、时间反向热核或半开端点结论。
6. **`Geometry.GeometricFlowsMinMax.VarifoldMonotonicity`：平面 Gaussian 算例可直接用。**
   要求子空间维数等于 k 及正尺度，公式取中心到平面的法向距离。
   另验证静态 varifold 在闭球包含于平稳域的条件下，归一化的开球质量比对半径单调；
   它不等同于 Huisken 随时间的演化单调性。
7. **`Geometry.Riemannian.SecondFundamentalForm`：对称性可直接用，度量桥接另做。**
   `TauCeti.Manifold.manifoldSecondFundamentalForm_symm` 定义在 PaperLib，
   取推前向量场的环境协变导数之法向部分；对源无边界 Hausdorff 流形中的点和 C² 映射
   给出两切向输入的对称性。与 Qin / LeanGeometry 的诱导度量及第二基本形式符号
   不能在本阶段假定已建立等价。

本阶段不把仅看过名字或源码尚未核完的陈述登记为可复用定理。也不要求建立上述全部桥接。

## 额外公理边界

PaperLib 的 `megatheorem` 是私有额外公理支撑的定理声明，`assert_no_sorry` 本身不足以拦截。
测试同时运行实际 `#print axioms` 和逐项传递公理白名单，只接受
`propext`、`Classical.choice`、`Quot.sound`。例如尚未接入的
[`allard_epsilon_regularity`](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Geometry/GeometricFlow/AllardRegularity.lean#L988)
在源码以 `megatheorem` 声明；不把它或依赖它的推论登记为正式结果。
将来每次升 pin、扩大导入或增加候选，需重新跑公理与数学接口核对。

## 统一平凡联络

旧根入口透过 QinCompat 声明 `CovariantDerivative.trivial` 和 `trivial_apply`；
PaperLib 的曲率演化导入链又从 TauCeti 获得同名声明。旧版最小复现是同时导入
`LeanGeometry.Imports.Bundles` 和 `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial`，
两个顺序都在 Lean 装载时失败。

现在只由 TauCeti 定义该联络。显式调用从
`CovariantDerivative.trivial I M F` 改为 `CovariantDerivative.trivial (I := I) (M := M) F`。
直接调用 `trivial_apply` 时也用命名参数指定 `I` 和 `M`。原 Qin 兼容模块用 `@[expose]` 公开了定义体。
在普通 `module` 消费文件里，下面这个求值等式原来可用 `rfl`，迁移后需显式使用求值定理。

```lean
-- 沿用下游测试中的 I、M、F、σ、x 和 v。
example : CovariantDerivative.trivial (I := I) (M := M) F σ x v =
    mvfderiv (I := I) σ x v := by
  rw [CovariantDerivative.trivial_apply]
```

旧的 `QinCompat.Geometry.Connection.Trivial` 导入改用 `LeanGeometry.Imports.Bundles`。
原 Qin 的 `trivial_contMDiff` 迁到同一个 TauCeti 联络上，仍使用一般的非平凡赋范域和
`IsManifold I 1 M`，并非用 TauCeti 原来的实域、C² 情形替代。原用法的求值公式与通用
光滑性有单独回归，七个 PaperLib 模块在同一文件中导入真实的 `LeanGeometry` 根入口。

## 普通文件中的联合导入

原有 `module` 测试可以通过，但省略文件头的 `module` 后，先导入 LeanGeometry 或先导入 PaperLib 都会触发重名错误。完整载入依赖时，QinCompat 与 TauCeti 都声明了 `Convexity.StdSimplex.contractibleSpace` 和 `Convexity.StdSimplex.locallyPathConnectedSpace`。

[Qin 兼容补丁](../compat/qin/qin-13c41a6-euler.patch)只调整这两个有限指标实例的名称和优先级，保留各自的假设与证明。TauCeti 的可缩性实例还适用于无限非空指标。[普通导入测试](../test/independent/PaperLibImports.lean)在 `lake test` 之后载入整个联合测试模块，同时验证非空无限指标的可缩性、空指标上的局部道路连通性，以及两条秦库证明的直接调用。

## 在 `892ba9c` 上的独立复核

- 原有 15 个 Lake 锁项逐项不变。16 个 Git 包的地址和实际检出提交均与根锁一致。FormalPapers、Mathlib、TauCeti、cslib 和 cslib-frontier 各自锁定的依赖也与根锁一致。
- 隔离旧 Qin 构建目录后生成 119 个模块，确认没有旧联络源文件或编译产物。复用 Mathlib 官方缓存和已有构建产物，从源码编译 48 个 PaperLib 模块。`lake build --wfail`（11,076 jobs）、`lake test --wfail`、`lake test`、四个独立高斯密度检查及普通文件联合导入均通过。另用两种顺序直接导入根入口和七个 PaperLib 模块，均通过。
- 对照 702 个 LeanGeometry 模块，主分支 4,412 个不同的非内部声明均保留原类型指纹、宇宙参数、所属模块及传递公理。另有一条原属 Qin 兼容包的 `CovariantDerivative.trivial_contMDiff` 现位于本库。此统计限于本库模块，外部联络与单纯形实例的调用变化见上文。
- 追踪 48 个 PaperLib 模块的 4,854 条声明及三条联络声明的类型和证明依赖，共检查 96,127 个不同常量，仅见 `propext`、`Classical.choice`、`Quot.sound`。在临时副本中加入一条间接依赖私有额外公理的定理，白名单检查按预期拒绝。范围仅限本次导入链。
- 逐模块调用 Lean 的 `replayFromImports` 重放 57 个模块，包括 48 个 PaperLib 模块、两个联络相关模块、Qin 标准单纯形模块、本库入口、两个测试入口和三个关键文献结果模块。全部通过。

## 初次接入的构建证据（`1c1cb57`）

- 对七个精确目标运行 `lake build --wfail @FormalPapers/+PaperLib.路径:olean ...`，48 个 PaperLib 源文件全部从源码构建，未修改上游源文件。共 12,139 个 Lake jobs，用时 24 分 24 秒（复用阶段一已建立的本地库和 Mathlib 缓存，PaperLib 和新需要的前置为首次构建）。
- 统一后，`lake build --wfail`（10,510 jobs）、`lake test` 和 `lake test --wfail`（测试闭包 14,404 jobs）均退出 0；四个独立 Gaussian/initial-density 入口检查也通过严格警告模式。
- 同一个测试文件直接导入 `LeanGeometry` 和上述七个 PaperLib 模块，调用 10 条上游声明，并检查平凡联络的声明来源确为 TauCeti。10 条上游声明以及 `trivial`、`trivial_apply`、`trivial_contMDiff` 均只依赖三条标准公理。原测试另在任意域和 `IsManifold I 1 M` 下调用保留的光滑性实例。
- 与 PR #12 的根入口快照对照：4,197 个共同导出声明的类型指纹与传递公理一致。新增联络光滑性证明的来源为本库；两条 Lean 自动生成的 `.congr_simp` 缓存项不再记在原 LeanGeometry 模块中，不是数学接口的删改。
