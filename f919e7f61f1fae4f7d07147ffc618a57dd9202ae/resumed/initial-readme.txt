# P6.1 联合审阅收束 · 整 Varifold 与 Brakke 流

[开发提交 f919e7f](https://github.com/FilSid/LeanGeometry/commit/f919e7f61f1fae4f7d07147ffc618a57dd9202ae) · [对照基准](base) · [来源索引](https://github.com/FilSid/LeanGeometry/blob/f919e7f61f1fae4f7d07147ffc618a57dd9202ae/papers/GMT-stack/README.md) · [持续验证的平面重数测试](https://github.com/FilSid/LeanGeometry/blob/f919e7f61f1fae4f7d07147ffc618a57dd9202ae/test/LeanGeometryTests/BrakkeMultiplicity.lean)

**本次数学范围的审阅已结束。合并状态仍为 NOT READY。** 以本版的具体声明、约定和实际调用为限。三位独立 Codex 审阅者从原文和锁定数学上游重建目标，另三位对 A、B/C 和更早的记录进行当前版本复判。均为独立 AI 审阅，尚无人类同行评审。以下新增的推论及反例保存在测试或证据中，未增设公开 API。

## 三个数学问题

### 一、权测度决定了什么

[独立目标](integral/target.md) · [逐项分析](integral/review.md) · [最终复判](integral/final-review.md)

在有限维实内积 Borel 空间的同一开集上，**两个满足本库可求长表示的 Varifold，若空间权测度相同，则联合测度相同**。[证明](integral/Integral.lean)先用密度正性恢复载体到零集之差，再用未加权载体的单位吹起唯一性识别切平面，最后在共同权测度上推前。无须两套代表逐点相同。

- [错误平面标签](integral/WrongPlane.lean)把平面中的横轴长度仍放在横轴上，却给它配上纵向切线。所得联合测度保留原权重和局部有限性，失去可求长表示。只核对位置边缘会遗漏错误。
- [零集修改](integral/NullChange.lean)对任一非零正维整 Varifold，在载体一点把重数改为 $1/2$，并任选平面。仍可表示同一个整 Varifold。零维按点计数，此修改可能改变测度。[重数补充检查](integral/Multiplicity.lean.in)核对了双倍原子和半权原子。
- [从平面到投影](bridge/D.lean)对任意位置和投影可测矩形核对联合质量。转换保留同一载体和重数，正维条件保留，不要求余维一。[去点例](bridge/Puncture.lean)中原点质量为零，原点仍属于环境空间支集。域外零质量没有排除这一现象。

### 二、整性约束的是哪些时间片

[独立目标](time/target.md) · [定义、积分与端点](time/review.md) · [实际检查](checks/second-look.log)

设 $m>0$，$E$ 的维数是 $m+1$，$P$ 是过原点的线性超平面。记 $\nu=\mathcal H^m\!\restriction P$，$I$ 是 Lebesgue 测度非零的区间，允许无界。对 $c\in[0,\infty]$，全空间常值族 $\mu_t=c\nu$ 满足

$$
\text{LeanGeometry 整 Brakke 流}\quad\Longleftrightarrow\quad c\in\mathbb N
\quad\Longleftrightarrow\quad\text{PaperLib 整 Brakke 流}.
$$

[附加证明](clients/Classification.lean.inc)和[独立复判](clients/verification.md)涵盖零和无穷。任取一个满足整性条件的时间片，限制其权测度恒等式到平面，对非零且 σ 有限的平面面积使用密度唯一性。无需假设环境 Hausdorff 测度 σ 有限，也不预设提升、载体或平面场。反向用零流和静止整平面。另有[独立的次单位重数排除法](bridge/Subunit.lean)，在 PaperLib 侧只需权重支配与单位球面积。正整数重数还可以在任意时刻消失，消失时刻的值为零。

- 正时间测度保证能选出好切片。[初时例](time/HalfEnd.lean.inc)给出仅在初时取半权平面的流，初始权测度没有任何整提升。更一般地，在右半时间轴初时可放置任意紧集上有限的测度，随后立即取零。时间积分忽略该点，有序端点的不等式仍须逐一检查。
- [右端检验](time/MassDrop.lean)在任意开域取内部紧支撑凸起函数 $g$，以 $(t-a)g(x)$ 检测终点。若 $a<b$ 且 $[a,b)$ 一直为零，则 $\mu_b=0$。[两种历史](time/Plane.lean)也说明保留到终点和恰在终点消失都可能合法，二者时间上几乎处处相等。随意更改终点可能使流失效。

### 三、与 PaperLib 比较到哪一步

[原定目标](bridge/target.md) · [逐项比较](bridge/review.md) · [端点反例](bridge/Endpoints.lean)

本库从全空间流沿同一测度族正向转换，保留统一选取的切片和曲率见证。一般局部开域的零延拓、一般逆向命题，以及各类代表的完全等价性均未声称。上述双向分类依赖特定平面族。PaperLib 可以把消失流限制到两个分立时刻，本库要求时域为区间。这个反例不处理相同区间上的一般逆命题。

[只在时间片上非负](bridge/NoExtension.lean)的 $t f(x)$ 在 $[0,1]$ 可作测试。取 $f(0)=1$，若保持片上原值并作全局非负的光滑延拓，原点处的时间导数既要为零又要为一。[逐时紧支撑](time/Test.lean)的 $g(tx)$ 也可能没有共同的紧支撑集。这些区别说明测试类需要单独比较，未排除通过逼近得到其他结论。

**保留的数学边界。** 半平面边缘与完整平面的半权重已在[上一批](../70cde24f2620bbc169cbec83bab87d159147cfd9/README.md)区分。本次没有证明一般仿射平移、单位正则性或光滑流到 Brakke 流的 Proposition 14.6.2。未预做 P6.4 的可忽略面积扰动下单位切平面转移。
