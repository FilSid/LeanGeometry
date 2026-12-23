# 局部第一变分独立数学评审

**通过。** 评审人 Codex first_variation_a，作者 Hong-Rui。范围为提交 `0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b` 的 [FirstVariation.lean](https://github.com/FilSid/LeanGeometry/blob/0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b/LeanGeometry/GMT/Varifold/FirstVariation.lean) 中全部 8 个公开定义和 6 个公开定理。精确限定名见 [preliminary.json](preliminary.json)。这是对该提交的数学判定，正式验收另需该提交的完整构建、测试、审计和签发记录。

## 目标与范围

先读 [GMT-stack 第 4–34 行](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/varifolds.tex#L4-L34) 并记录 [独立重构](expected.md)，再读提交、旧审阅与调用。源文第 21–34 行给出测试场、切向散度、平稳性、局部有界和全曲率恒等式，提及可能存在奇异项。极分解和另加法向条件属于本项目指定的细化。八个定义与六条证明均逐一核对。

[Basic.lean](https://github.com/FilSid/LeanGeometry/blob/0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b/LeanGeometry/GMT/Varifold/Basic.lean) 的 weight 是第一坐标推前。IsOn 要求 U 开，权重于其补集为零且在 U 的每个紧子集有限。OpenGA 的无向 m 维子空间带正交投影诱导距离及 Borel 结构，Grassmannian 紧致。对 Borel 位置空间，这一模型允许把 U 上的测度向外延零，允许靠近边界的质量无界。源文范围 1 ≤ m < dim E 全部适用。Lean 允许任意自然数 m，超过维数时平面空间为空。原始积分和若干谓词在任意可测结构也可书写，几何解释限于 Borel 设置、IsOn 与合格测试场。任意函数上的全定义 fderiv 和积分值本身不能保证可微性与可积性。

## 逐项核对

| 行 | 声明 | 结论与依据 |
| --- | --- | --- |
| 30–32 | IsTestFieldOn | 取全空间 C¹ 场，闭支撑紧且在给定集合内。U 上的紧支撑场在边界每一点附近为零，故延零后仍 C¹。 |
| 34–37 | tangentialDivergence | 正交投影左复合导数，取全空间迹。用切平面规范正交基补全，法向对角项为零，切向项由投影自伴性化为源文之和。无维数因子。 |
| 41–44 | firstVariation | 在位置和平面的联合测度上积分，未把切平面信息压缩成权重。 |
| 46–52 | HasLocallyBoundedFirstVariationOn | 对每个内部紧集先选非负实常数，再量化所有一致范数至多 1 的场。下述客户端给出源文要求的估计。反向将紧集嵌入相对紧开邻域并取单位球即得。 |
| 54–57 | IsStationaryOn | 对全部内部测试量化，保留 IsOn。 |
| 59–66 | HasMeanCurvatureOn | H 在 U 内相对于权重局部可积。每一配对可积且完整变分为负配对积分。配对可积性由紧支撑、有界性和局部可积在 Borel 情形保证。 |
| 68–78 | HasFirstVariationDecompositionOn | 正测度 σ 集中于 U，内部紧集有限且与权重互奇异。ν 对 σ 几乎处处强可测、单位长。两配对都要求可积，奇异配对带正号。 |
| 80–83 | HasOrthogonalMeanCurvatureOn | 在完整恒等式外要求联合测度 V 几乎处处 PₛH(x) = 0，不需单值切平面场。 |
| 87–111 | IsOn.integrable_tangentialDivergence | 以正交基有限和得到连续性。位置支撑的原像因平面空间紧而紧，质量用 weight_apply 控制。其外导数为零，得到实际可积性。 |
| 113–116 | hasFirstVariationDecompositionOn_zero_iff | 零测度下极场条件空真、配对积分为零，任意 ν 均可。 |
| 118–122 | hasOrthogonalMeanCurvatureOn_zero_iff | 零场局部可积、各项配对与投影为零，恰得平稳性。 |
| 124–127 | isStationaryOn_zero | U 开时零测度的推前与所有第一变分均为零。 |
| 129–156 | HasFirstVariationDecompositionOn.locallyBounded | 先固定紧集 K，取 C 为 K 上 H 的 L¹ 范数加 σ(K)。测试场在 K 外消失，Cauchy–Schwarz、σ 几乎处处单位长和积分三角不等式给出界。奇异性不参与这个方向的估计。 |
| 158–161 | HasMeanCurvatureOn.locallyBounded | 以 σ = 0、ν = 0 归入前者。 |

## 可执行复核与下游

仅导入 `LeanGeometry.GMT.Varifold.FirstVariation` 的 [client.lean](client.lean) 经 `LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -DautoImplicit=false --stdin` 验证，退出码 0。[输出](client.log) 逐个列出 14 个声明的传递公理，均仅为 propext、Classical.choice、Quot.sound。

- 第 10–43 行从闭包紧且包含在 U 内的 W 出发，先取统一 C，再对所有场和上界 M 得到 |δV(Y)| ≤ C M。显式推导导数、投影迹和积分随标量缩放。M = 0 时由 Y 恒零单独处理，避免零除。取连续紧支撑场范数上确界即得源文形式。
- 第 45–56 行同时提取迹可积性、互奇异、极场单位长、δV(X) 加正则配对等于奇异配对及局部有界性。[改错符号的对照](wrong-sign.txt) 在消项处[如期失败](wrong-sign.log)，仅表示此检查能辨认符号。
- 第 58–78 行证明若某测试场对权重几乎处处为零但变分非零，则不存在完整曲率表示。也核对任意极场的零奇异项、法向条件、零曲率和平稳性的等价、空测度特例。该条件检验本身未构造带奇异项的例子。

Compat.Varifold.FirstVariation.Basic 用同序迹进行推前比较。Compat.Varifold.FirstVariation 仅在具备完整恒等式和联合几乎处处法向性后转移曲率。Compat.Varifold.Stationary 双向改写测试恒等式。Brakke.Basic 对几乎处处时间使用完整正交曲率，Brakke.MassDrop 在零切片利用零测度保留任意曲率代表。与先前 P6-review 数学检查和 P6-accept 变分兼容接口的结论一致。上述调用不纳入本次 14 项判定。

从局部有界推导分解存在、唯一性和自动法向性均未主张。没有从 H = 0 且仍有奇异项推出平稳性，未归入源文后续的平面平稳性或单调性定理。
