# P6.2 独立新研究者只读恢复记录

首次读钟 2026-12-23 16:02:59 UTC。16:03:41 前已定位两条路线、平面反例和固定切片测试，16:03:50 前定位讲义实际残差的进展，16:04:34 前完成证据树静态核对。时钟只反映本轮检索，环境准备、编译和接续证明均未计入。

只读取恢复的 code、evidence。源码及下列无前缀行号均为 `f919e7f61f1fae4f7d07147ffc618a57dd9202ae`，对照基准为 `2b22c85444be823e052204b37bd1d9298de13c69`，差异 262 个路径。E 指证据提交 `b69f52c3292e2a958bca31bde1a04c6713e31c1b`，D 指其下同源码全 SHA 目录。487 个证据文件的路径、Git blob 与恢复的 `origin/evidence/p6` 树一致，486 项 SHA256SUMS 和 D/checks/locks.sha256 四项均通过。抽查本地 Markdown 相对文件链接未见断链。未联网核查原文，未执行 Lean/Lake、历史脚本或新证明。此轮可评估独立定位和解释，不能证明异机中断后接续推导、编译来源、正式验收或提速。

## 从哪进入

`AGENTS.md:3–12,16–28,38–43` → `.agents/skills/geometry-research/SKILL.md:8–22` → `roadmap/agent-workflow.md:70–107`。主题页留一份简短交接，按源码、版本、反例和原始调用重新判定。不能从远端检出推断所有未跟踪、忽略或机外草稿都已保存。技能索引见 `.agents/INDEX.md:7–29`，历史 13 项校验见 D/checks/skills.log:1。根锁为 Lean 4.36.0，Tau Ceti d91980bd、Mathlib fc4f59e5、FormalPapers 91adefe6，见 `lean-toolchain:1`、`lakefile.toml:13–17,35–44`。本地可读引用和范围，不含完整上游环境。

## 能独立重建的数学问题

1. **GMT 主线。** `README.md:33–45,119–127` → `roadmap/README.md:13–36,96–104` → `docs/knowledge-map.md:22–28` → `papers/GMT-stack/README.md:5–29` 和 `docs/research-progress.md:9–36`。GMT-stack 版本 6d830a85434f518f8bd2530f71eeeea850a550eb。目标是可测、可数 m-可整流、局部面积有限的载体上几乎处处存在单位吹起。归一化用 μHE，正尺度全趋零，对全部连续紧支撑测试，局部有限只需基点一邻域。带权极限保留正有限重数，见 `LeanGeometry/GMT/Rectifiable/TangentPlane.lean:24–41`。密度一和正维 PaperLib 严格外锥条件为已知方向，零维仅在测试另作计数。半平面边缘满足该锥条件、密度为 1/2，却对任何同维平面都没有正有限重数的平坦切测度。完整平面乘 1/2 有平坦吹起。见 `test/LeanGeometryTests/TangentConeCompat.lean:16–55,61–87`、`LeanGeometry/GMT/Rectifiable/HalfPlane.lean:64–81,113`、E/70cde24…/README.md:7–9。反例只排除逐点逆推，未排除几乎处处结论。
   
   **首个可继续的问题**见 `roadmap/gmt-and-mcf.md:81–114`。从可测 N⊆M 在 x 的单位吹起，及遗漏面积为 o(r^m)，向 M 转移，保留局部有限和同平面。平面外加离 x 正距离的集合是建议用例。此前局部化见 `LeanGeometry/GMT/Rectifiable/Density.lean:37–69`。图块上的吹起、遗漏面积估计、几乎处处存在、可测选取和开域局部化须分开。 `LeanGeometry/GMT/Varifold/Integral.lean:25–40` 还要环境空间可测平面场，域外给默认平面涉及维数。Tau Ceti #58039 只是未并入参考。D/README.md:43 明记未预做该转移。一般第一变分分解由局部有界性推存在与唯一仍开，现有反向蕴含见 `roadmap/gmt-and-mcf.md:116–141`，光滑比较可直接做无边界恒等式。

2. **MCF 到 Brakke。** 首个联合目标是 14.6.2，光滑闭嵌入超曲面流的面积给整 Brakke 流，在每个紧时间段取等号。`roadmap/gmt-and-mcf.md:143–173` 将 M1–M4 分开。M1 的三条固定时刻调用在 `aaacde0` 入测试，见 `test/LeanGeometryTests.lean:15`、`test/LeanGeometryTests/FixedTimeSlice.lean:13–14,27–35,38–59,64–90` 和 `roadmap/research-planning.md:217–244`。已得含端点的材料连续平面场、图微分像及推前的第一边缘，覆盖多张仍按材料计数。下一项是固定切片在闭球上的可数 Lipschitz 覆盖，保留端点，参照 `LeanGeometry/MeanCurvatureFlow/Basic.lean:27–39`，勿将 `Material.lean:65–69` 的开时域假设加回。另缺像上可测场、近似切面、面积识别与嵌入重数一，再做法向弱曲率、含切向速度的时变测试输运及统一见证和局部界下的积分。终时高斯密度和带符号 Huisken 公式都未解此题，见 `papers/GMT-stack/README.md:119–131`。
   
   **有效反例及层级。** `LeanGeometry/MeanCurvatureFlow/Brakke/Basic.lean:22–28,48–74` 用正维余维一、时段统一空间紧支撑，所有时刻保留实际权重，整性只在几乎处处时间要求。全空间向 PaperLib 单向转换。公开单位平面见 `test/LeanGeometryTests/BrakkePlane.lean:13–23`，`MassDrop.lean:94–100` 的一般结论是终点测试积分非正。 `fb79f68` 已登记私有重数测试，见 `test/LeanGeometryTests.lean:18` 和 `test/LeanGeometryTests/BrakkeMultiplicity.lean:91–125,128–131,180–206`。线性超平面任意正整数重可在任意时刻消失，跳点已为零。正长度闭区间上的常值正有限权重须为整数，换提升无效，半权仅保留初时可行。D/clients/Classification.lean.inc:34–53 扩到正测度区间和扩展非负常数，D/resumed/ThreeHalves.lean.inc:24–51 先取几乎所有时间再取任意平面，同一例外集排除 3/2。二者为外部片段，依赖同一输入中前序私有声明，见 D/resumed/README.md:10–20。平移、单位正则性、相同时段的一般逆转换和任意开域零延拓均没有由此解决。

3. **Ilmanen 断点。** `papers/Ilmanen1995/README.md:3–11` 中定理 3 限 0<ε≤1，平坦开圆盘 R=2、ε=13 阻止直接沿用印刷版。定理 1 的每球分支子列见 `LeanGeometry/Ilmanen1995/GaussianUnitComponents.lean:44–62` 和 `UnitComponentLimits.lean:45–56`。交叉平面的测试提醒不能直接对总支撑作单图。下一步是将 R57–58 局部化于每一张，跨球共同子列、兼容和全局拼装仍缺，定理 1、2、4 均未结，见 `docs/research-progress.md:1033–1039`。恢复前先看 `roadmap/README.md:119–129,191–196` 的迁移停止条件，`LeanGeometry/MeanCurvatureFlow/Basic.lean:4` 仍直接导入论文模块。

4. **另一个领域选 Tosatti–KAWA。** `README.md:138` → `roadmap/README.md:52–56` → `docs/research-progress.md:1041–1049` → `papers/Tosatti-KAWA/README.md:3–21,29–40,48–53`。父、子包单独锁定和测试。v5 讲义 52 条编号证明性命题中原结论 15 项、订正 1 项、部分 17 项、未完成 19 项。引理 2.1 的不连通双副本排除单一常数唯一性，逐分支版已证。以下路径相对此包。短时存在 3.5 已有标量归约、唯一性和相容初值构造。同指数 Hölder 半范数的平移连续性被 `LeanWorkspace/KAWA/HolderShift.lean:97–109` 排除，即便初时附近为零。实际对数行列式残差在固定有限紧图覆盖上的平移收敛已有 `ShiftJets.lean:485–507` 和 `checks/ShiftJets.txt:111–117,154–155`。下一步核对坐标范数与 g₀ 协变导数及平行移动范数，另缺完备性、算子 Fréchet 可微、线性初值同构、扰动和正则性，见 `docs/Checklist.md:101–108`、`docs/NewResults.md:38–46`。3.1 的终时结论有正阶估计前提。未将项目核读当作者勘误。

## 按优先级的最小修补建议

- **高，避免重做平面重数。** `examples/proof-view/README.md:7–8`、`examples/proof-view/plane.json:7` 的“更高重数仍开”与 `roadmap/gmt-and-mcf.md:234`、`papers/GMT-stack/README.md:97–111` 冲突。读者示例来自 508ac15，早于 fb79f68。同步澄清 `README.md:53`、`roadmap/README.md:35` 中易误读的范围。示例及公开定理仅演示单位线性情形，私有测试已含任意正整数线性情形，平移仍开。链接原测试即可，保持公开 API、示例测试名和证书范围。
- **高，保留准确版本配对。** `roadmap/README.md:78–106` 仅链浮动证据分支，未明示 f919e7f 此批已收束，`roadmap/mathematical-review.md:259–267` 的历史数据不宜充当当前缺项。从源码看不到独立试验的精确入口。补一处固定源码 SHA、证据 SHA、基准及 E/research/README.md、D/README.md 路径即可，注明范围。E/README.md:12–23 已提示另存证据提交，示例默认本地 `refs/heads/evidence/p6` 在本检出不存在，只有远端跟踪引用。离线直接用独立记录的完整证据 SHA 转到 Git 对象，勿依赖分支当前指向。E/research/README.md:5–17,31–61 以 f2d5ae9 的 PaperLib 静态坐标平面及各自原版迁移试验为准，零维和任意时间集不可混入主库定义，4.37、4.38 补丁未升级根锁。
- **中，避免重复做坐标平移。** `papers/Tosatti-KAWA/docs/Errata.md:142` 仍说尚待截断及正则性。说明此处按早期诊断保留，链接同包 `docs/NewResults.md:40` 或 `docs/Checklist.md:106` 区分已证坐标结果与完整讲义范数。保留反例及“定理 3.5 未完成”。讲义由 887c921 收录，`docs/Verification.md:3–11` 的外层 4.35.0 是旧记录，建议只加历史时点标记。
- **低，改善发现性。** `roadmap/gmt-and-mcf.md:91–98` 是 5d58514 的历史截面，可补指 `papers/GMT-stack/README.md:17–24` 对零维测试及更强反例的说明。知识索引列公开声明的范围可保留。 `docs/research-progress.md:9–36` 中 38a18a57 的模块数是历史审计，不能替换本批。无需另造第二套进度表。

## 验收边界

D/README.md:5,43–60,74–81,83–101 报告当前数学范围已复判，101 项加 5 项含定义和上游复用，26 份证书及 Starter 单列。D/checks/replay.log:149–150 记录类型和公理对照。与 70cde24 比较只动五个路径，LeanGeometry 子树相同。证据包含历史同机新上下文、选定产物重建和论文包复用观察，仍需异机真实中断接续和上线验证。旧证不转用于新提交。此次只读恢复对入口及研究边界可用，合并仍为 **NOT READY**。
