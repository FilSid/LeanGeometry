# 固定片材料平面下降到环境空间的独立审阅

审阅者为 `/root/m1_review_p62`。基线为 `f919e7f61f1fae4f7d07147ffc618a57dd9202ae`。第一节在打开环境平面文件前记录。

## 1. 预期、反例和范围

参照 [先前独立重建的 M1 范围](slice.md)、`roadmap/gmt-and-mcf.md` 第 145–175 行、`papers/GMT-stack/README.md`、`test/LeanGeometryTests/FixedTimeSlice.lean` 和 `LeanGeometry/GMT/Varifold/Integral.lean` 第 26–40 行。校对对象为 GMT-stack `6d830a85434f518f8bd2530f71eeeea850a550eb` 的 14.6.2（`8F7B94661BFD`）中，光滑闭嵌入超曲面流的**单个时间片**。本地材料给出源索引与子目标，未提供 TeX 原文。

- 对紧光滑材料流形 P 的任意 `A : GeneralSmoothFlow n P I` 和任意 `t ∈ I`，令 E 为欧氏 (n+1) 维空间，F 为此时的实际位置，μ 为实际 `A.inducedArea t`。若 F 单射，取旧测试给出的连续材料切平面 T，可望得到一个**定义在整个 E 上，Borel 可测**的 `S : E → OpenGA.Grassmannian E n`，对所有 p 满足 `S (F p) = T p`。T 的平面是 F 的微分像，同一 S 因而在所有图上与坐标微分的像相符。像外取值不影响推前。在像集上甚至可要求相对连续，不应要求整个 E 上连续。
- 同一 S 应给出 `(F,T)₊μ = (id,S)₊(F₊μ)`，这里下标 ₊ 表示推前。不能仅凭两个联合测度有相同第一边缘断言其相等。若与载体结果结合，三项载体性质应对同一 `range F` 保留。这个图等式只以位置推前为底测度，`RepresentsOn.graph` 另需证明该底测度等于归一化 Hausdorff 测度在像集上的限制并用零延拓密度表示。还缺 `HasUnitTangentAt` 的吹起证明。对每个 t 存在 S 不能直接给出时空联合可测性。
- 由紧域到 Hausdorff 空间的连续单射可用 Mathlib `Continuous.isClosedEmbedding`、`Topology.IsClosedEmbedding.measurableEmbedding`、`MeasurableEmbedding.exists_measurable_extend`。最后一条需要对每个像外点也能给出平面，n ≤ n+1 保证存在。不能简单假定 P 有点，n = 0 及空 P 均值得保留。再用 `Measure.map_map` 化简，不需要 μ 有限或另设 σ 有限。更宽的逐点适用条件是 T 在 F 每条纤维上恒定，此时可由紧商映射在像上连续下降。单射足以处理源命题。
- 横截相交的两条圆在交点处有两个不同切线，对所有材料点同时要求下降会矛盾。单个圆的双覆盖则有一致的切线，可以下降但推前长度翻倍。单位圆的切线映射到实射影直线后绕行两周，若整个平面都能连续延拓，会在填充圆盘上给出零伦，故全球连续要求过强。同一位置上分给两条不同直线各一半的联合原子质量有确定的第一边缘，却不可能是它在某个单值平面场下的图推前。

## 2. 最终整合稿与两个片段的逐项比较

独立预期记录的 SHA-256 为 `8ae01224df44b647aa2d5f229034e011858c58d11ff29e060e8db3b2ad3f1099`。以下结论适用于唯一核对的整合稿。

| 文件 | SHA-256 |
| --- | --- |
| [Integrated.lean](../clients/Integrated.lean) | `0a61a6ebe6f1ed29759fa203c4c3e063d22ae309fa36f99ceb9581de1662384d` |
| [SliceRectifiability.lean](../slice/SliceRectifiability.lean) | `87c411d1bdf6f188453fecf58b4ed48e8a70c4a5a67b470812d26bed0e84950d` |
| [AmbientSlicePlane.lean](../handoff/new/AmbientSlicePlane.lean) | `26c01a75a33eec2003e234740f14b9e1df8c5ce4f21e7d79f207779cc2040fc1` |

对照两个片段的原样拼接，整合稿增加 `import all LeanGeometryTests.FixedTimeSlice`、`import LeanGeometry.GMT.Varifold.Basic` 和 `import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace`，调整空白并删去拼接提示与重复的 `V(n)` 局部记号。直接拼接导致的歧义已经消除。数学声明和证明主体无改动。前 186 行沿用[载体逐条意见](slice.md)，新增部分如下。

| 整合稿行号 | 复核结果 |
| --- | --- |
| 200–206 | `nonempty_hypersurface_plane` 用 `finrank_le_iff_exists_linearMap` 在两个欧氏空间间得到单射，取像及 `LinearMap.finrank_range_of_inj` 构造真实 n 平面。包含 n = 0，无需假定 P 有点。 |
| 208–225 | `exists_ambient_slice_plane` 的前提为光滑紧材料空间、Borel 结构、实际流、域中时刻及仅在该时刻的位置单射。位置单射与浸入、紧性足以涵盖源命题的嵌入情形。不要求整个时间集开放，也未要求所有时间的嵌入或时空联合正则性。三条载体性质、同一 T 与 Q、点态因式分解、空间微分像、图等式和第一边缘公式并存。 |
| 226–239 | 直接消费 `slice_carrier` 及 `exists_continuous_slice_plane`。从连续单射取闭嵌入，再用可测嵌入延拓材料场，故环境场是 Borel 可测，且与真实材料场处处一致。用诱导拓扑等价将材料连续性转为像上的相对连续性。微分像等式严格使用同一场的点态一致性。 |
| 240–242 | 图映射由可测恒等映射与 Q 的积得到可测性。先用 `Measure.map_map` 合并位置推前与图推前，再用因式分解。这直接给出联合测度相等，不依赖由第一边缘唯一反推出联合测度的错误推论。 |
| 248–260 | `exists_ambient_slice_plane_at_endpoints` 允许 a = b。先选 t 和 t = a 或 t = b 的证据，只要求所选端点的单射。端点可以分别取场，未断言同一个 Q 适合不同时间。 |
| 264–269 | 空材料空间的匿名客户端使用 `isEmptyElim` 证明单射，见证由主结论提供。它验证给定空域流时可应用主结论，没有显式构造这种流。 |

## 3. 复用、边界与独立结论

- 已直接使用锁定 Mathlib 的 `LinearAlgebra/Dimension/Free.lean` 第 194 行、`Topology/Separation/Hausdorff.lean` 第 684 行、`MeasureTheory/Constructions/BorelSpace/Basic.lean` 第 694 行、`MeasureTheory/MeasurableSpace/Embedding.lean` 的 `exists_measurable_extend`、`Topology/ContinuousOn.lean` 第 838 行和 `MeasureTheory/Measure/Map.lean` 第 206 行。可测延拓无需另写逆函数或选择有点的材料流形。未查到可以直接给出本命题全部共同见证的上游定理。Tau Ceti 的可测近似切投影定理以可整流集为输入，给出几乎处处的锥估计，不能代替本处处处符合实际空间微分的平面选择，也不能取代单位吹起证明。
- 几何上可把单射条件放宽为在每条纤维上给出相同平面。此时须先在商空间上做下降。双覆圆表明这不能同步推广重数一结论。在现有基于嵌入的 M1 范围内，未发现需增加此前提或改写证明的理由。
- 用先前独立编译的原仓库 `LeanGeometryTests.FixedTimeSlice` 和指定恢复依赖，对上表整合稿**直接**运行 Lean 4.36.0 `lean -DautoImplicit=false -DwarningAsError=true Integrated.lean`，退出 0，无诊断，散列复核相同。按行保留的 `assert_no_sorry` 均通过。此项是单个测试的严格检查。没有修改仓库、注册测试、重建全部依赖或重新签发主库验收证书。
- **独立数学意见为通过，限散列对应的私有组合测试。** `import all` 对已有测试的私有声明是必要的，此稿没有公开库接口承诺。它满足固定时刻 Borel 环境平面场、像上相对连续性、同一场的微分一致和位置推前上的图公式。仍须补齐归一化 Hausdorff 面积公式、重数一和光滑切平面的单位吹起，之后才能组成完整的 `RepresentsOn`。固定时间的存在量词也没有提供时空共同可测见证。完整 M1 及 14.6.2 维持 **NOT READY**。
