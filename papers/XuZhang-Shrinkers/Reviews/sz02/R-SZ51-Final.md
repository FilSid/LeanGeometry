# R-SZ51 · 本批审查结论

独立预期见同目录 `R-SZ51-Expectation.md`，SHA-256 `29eb919b77a3530b9955807c4965bfb36666a89214170e9d2914873c936d0532`。先读本地 Sun–Zhang v2 第 1、5–7 页及工作规则。预期只读锁定后才接触候选。数学初判另存 `R-SZ51-Initial.md`，SHA-256 `6683110f4731959b69f894711a482d92dafe480b2502c956c51087d22742db66`。没有参与候选生产、改写或集成。初判后读取 Current task，并在既有 Reviews 中按项目号及模块名检索，未找到本批四项的旧判词。

| 范围 | 被核查版本 | 结论 |
|---|---|---|
| SZ51 · LeanGeometry.Analysis.PoincareLelongPlane | d098edf5e80e64263afc55882e97f2a05bda86eb | 6 项定理，通过独立解析子目标审查 |
| SZ52 · LeanGeometry.Bridges.Kahler.PoincareLelongCoordinate | 81e0d76412f2774043c33e96dc69c76c974399af | 9 项定理，通过独立坐标分布系数审查 |
| SZ49 · LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchModel | 7770dc5698f21b256e815d4cb874bb84fbe376f4 | 结构、10 个字段和 4 项定理，事实核验通过，独立冻结待审 |
| SZ55 · LeanGeometry.Geometry.Complex.NormalPowerMap | 34ea208b0db69a37babec8172d554603bfd81302 | 1 个定义与 6 项定理，事实核验通过，独立冻结待审 |

**独立性限制。** 在独立预期锁定后、初判前查询状态时，工具自动展示 /cover 的完工摘要，包含 SZ49、55 的局部幂映射、复雅可比、检查及范围。与实际比对后要限定为商拓扑同胚和归一化坐标幂映射的解析性质。此两项不得用本判词充当初判前未见作者报告的独立冻结审查。状态列表对 SZ52 仅提及停在该编号，未展示其数学结论或证据。对 SZ51、52 均未见关联作者报告或先前判断。此处不作任何源文定理的冻结或交付决定。

## 逐项比对

* SZ51 第 27–79 行。Laplace 算子在 1,i 正交基给出实 Hessian 的迹。φ 为任意紧支 C² 实函数，a 为任意复数。用 `../experiment/mega` 定位并复核 pinned TauCeti `d91980bd` 的 DistributionalLaplacian 第 280–324 行。G=−log|z|/(2π) 对应 ∫G(z−a)Δφ=−φ(a)，且独立证明可积。换成 log|z−a|² 与 Δφ/2 配对正好是 +2πφ(a)。原点和任意极点的可积、积分声明均吻合，另有原点 log 局部可积。测试第 40–52 行核对一个点上改值与幂次，消除了对 log 0 取值的疑虑。
* SZ52 第 48–116、146–156、224–281 行。对所有 m≥0，使用 ℂ^(m+1) 的乘积 Lebesgue 测度。局部可积法向权重在全空间仍局部可积，实 C² 紧支测试函数乘该权重的 Hessian 或 localDDC 各分量绝对可积。切向导数先按纤维分部积分为零，再由 Hessian 对称性消除混合项。已核对 TauCeti 的 IntegrationByParts 第 206 行、VolumeRicci 第 21 行和 LeviTransform 第 110–136 行。此处 dC=−df∘J/2，localDDC 对应原文 i∂∂̄，即原文 ddᶜ/2。法向系数为 Im(conj(u₀)v₀)，对 log|z₀|² 得到该系数乘 2π 倍超平面 Lebesgue 积分。常向量取 (e₀, i e₀) 与逆序均经独立探针。所有平行切片的紧支连续限制也确实可积。登记测试第 63–79 行对任意标量形式 1−1/r 作线性组合，用于实际几何需另取真实 r≥2，不能把其中任意自然数当稳定子阶。
* SZ49 第 42–52、89–141、198–223 行。circleLevel 为真水平集，proj 是等价类投影，branch 是横向子空间与切片交集之像，linearFixingSubgroup 为逐点固定子群。给定 CircleQuotientChart 后，任意复余维一 D、稳定子为该逐点子群之像的提升点及其任意邻域可缩小得到幂图，使用 ProperSMul.exists_slice 排除其他轨道识别。对反射超平面 D，分支上的相对开稠密集处有此图，分支由首坐标零刻画，其余点圆稳定子平凡。登记测试第 36–54 行在同一图中核实幂指数就是实际圆稳定子阶。既有 ShrinkerCircleQuotientChart 第 35–55 行给出正则水平全纯有效作用下图的来源。商的 e 为同胚，不能从本项推断全局复解析过渡。
* SZ55 第 27–84 行。正规化后映射 (t,w)↦(tʳ,w) 对复赋范 F 解析，导数为法向乘 rt^(r−1)、切向恒等。复行列式要求 F 有限维。r≠0 且法向分量有简单零点时沿弧消失阶 r−1，切向分量无需解析。完备 F 上 r≠0 且 t≠0 时由可逆导数得局部双全纯。登记测试第 32–51 行使用同一 B.e 与 P.e 连接实际 quotient 及模型。未证明实 Jacobian 积分变换或约化体积公式。

## 复跑与限制

本地使用 Lean v4.36.0，逐个运行 `../scratch/xzcheck` 加上述四模块源路径及对应 `test/LeanGeometryTests/<模块末名>.lean`，八次均返回 0，见 `R-SZ51-Checks.log`。独立配对和依赖复核命令为 `../scratch/xzcheck ../scratch/sz02/R-SZ51-Client.lean`，成功返回 0，见 `R-SZ51-Client2.log`。探针首次缺了 KAWA 命名空间，已只修正探针并给积分变量显式类型。37 个不同条目的 assert_no_sorry 和 #print axioms 均通过，每项均只依赖 propext、Classical.choice、Quot.sound。测试在 test/LeanGeometryTests.lean 已登记。探针 SHA-256 为 `bb5d973b230ac0cd989281d49515afade20473e5149da76e581e12948d6bc698`，两份成功日志分别为 `0a9a94366bb73e73a9b1664636ac60949bb068ac6b05d099ffa0274839a26298`、`1d6a09b1a87e2880af956e55e1835cd73266921fc0623c3339891d0ac1f944fc`。

共享工作树检查结束时 HEAD 为 f2eee92afa0d4cf68214a069b37f5dab66906264。每组库文件及测试相对上表指定提交的 git diff --exit-code 结果均为 0。依赖 ShrinkerFixedComponent 中 gradient_smul 从私有变为公开，正文相同。本次没有在四个隔离旧工作树逐一重建全部依赖，亦未执行全仓库、CI 或全库私有声明审计。

**保留范围。** 这些是 Sun–Zhang (3.3) 和 Lemma 3.4 的局部前件。未证上文原文复余维疑点、全局有效除子和锥角、实际对数体积的分歧分解、跨图与高余维奇异集的流延拓、整个约化商上的 (3.4)。不把分支外局部等式或坐标测试等同于全局流结论。本批就此暂停。
