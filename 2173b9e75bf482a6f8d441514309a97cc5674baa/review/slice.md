# GMT-stack 14.6.2 的固定时间片，独立审阅

审阅者为 `/root/m1_review_p62`。基线为 `f919e7f61f1fae4f7d07147ffc618a57dd9202ae`。以下第一节在打开候选文件前写成。

## 1. 事先重建的目标、边界与检验

- 依据 `AGENTS.md`、`docs/acceptance.md`、`papers/GMT-stack/README.md`、`roadmap/gmt-and-mcf.md` 第 145–175 行及 `roadmap/research-planning.md` 的 Fixed-time slice。本地索引固定 Ao Sun 的 GMT-stack 版本 `6d830a85434f518f8bd2530f71eeeea850a550eb`，标签 `8F7B94661BFD`，对应 [brakke-flow.tex 第 24–29 行](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/brakke-flow.tex#L24-L29)。指定本地资料中未见该 TeX 正文，本审阅据本地索引、路线图和实际 Lean 定义核对这一子目标，不能代替对原文的逐行审阅。母命题要求光滑闭嵌入欧氏超曲面流的面积测度给出 integral Brakke flow，且每个紧时间段对每个合法测试达到等号。
- 已有 `test/LeanGeometryTests/FixedTimeSlice.lean` 构造材料空间上的连续切平面，证明任意可用时刻的微分像、坐标表达及联合推前的第一边缘。接续目标是在每个给定的合法时间证明**实际位置像集**的可数 n-可整流性。合理客户端先固定任意自然数 n、紧光滑 n 维材料流形 P、任意时间集合 I、`A : GeneralSmoothFlow n P I`，再取任意 `t : ℝ` 和 `ht : t ∈ I`，获得 `TauCeti.CountablyRectifiable n (Set.range (fun p ↦ A.position (t,p)))`。不能将 t 限定在 I 的内点或只取几乎处处。源命题在正维嵌入上，覆盖论证可放宽至浸入乃至任意 C¹ 映射，也适用于 n = 0 与空材料空间。无需法向速度方程或额外非退化前提。
- `MeanCurvatureFlow/Basic.lean` 的 `A.immersion t ht` 已给固定时刻的光滑性，直接与 `Geometry/Submanifold/MaterialCover.lean` 的全域光滑坐标复合。避免调用要求 `IsOpen I` 的 `GeneralSmoothFlow.smooth_chart_position`。由 `Huisken1990/ManifoldCoordinates.lean` 的全域图及有限子覆盖，紧性给出 `classicalMaterialCover`，其附带的 Borel 结构只服务于现有测度接口。把每张图的参数域穷尽为整数半径紧凸闭球，应用 C¹ 的局部 Lipschitz 估计，可使每个参数块映像完全覆盖实际像集且均位于像集内。每个 Lipschitz 常数可依赖映射、图及半径。为得到**有限面积**，可先用开球覆盖 P，再由紧性挑有限多块并扩大为闭球。可数块各自有限只保证 σ 有限。
- Tau Ceti 锁定于 `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`。`Geometry/MeasureTheory/Rectifiable/Basic.lean` 中的 `CountablyRectifiable` 要求以 `EuclideanSpace ℝ (Fin n)` 的子集作参数，按归一化 `μHE[n]` 忽略零集。材料坐标用 `Fin n → ℝ` 的上确界范数，需显式连续线性等价或双 Lipschitz 换元。可直接用 `CountablyRectifiable.of_lipschitzOnWith` 和 `.iUnion`。参数单位球面积不得未经换元就当成欧氏体积。若同时证明像集紧，则 Borel 可测。若证总面积有限，则由单调性得各个紧集上的有限性。这三条分别对应 `GMT/Varifold/Integral.lean` 的 `RepresentsOn.measurableSet`、`.rectifiable` 和 `.finiteArea`。
- 区分例与反例。嵌入圆球面是非平凡正例。将一条光滑缩圆流的每张圆片用二重绕行参数化，仍为光滑浸入，像集可整流且有限面积，材料面积的推前却是像集长度的两倍。若两条浸入弧横交，交点可有不同材料切平面，不能据材料连续性直接下降为处处单值的环境平面场。平面内高度 0、1、1/2、1/3、… 上各放一条长度 1 的水平闭线段，其并紧且可数 1-可整流，总长度无穷。光滑有界映射 x ↦ sin(x²) 也无需全域 Lipschitz 常数。区间 [a,b] 两端可在 I 内却无开时间邻域。覆盖证明应同时兼容这些界限。
- 完成此步仍须另证嵌入时 `(A.inducedArea t).map Fₜ = μHE[n].restrict (Set.range Fₜ)`、单位吹起与光滑切平面的相容性、环境可测平面场及实际联合测度的图表示，才能宣告 M1。M2–M4 还要求第一变分与曲率、含时间导数的输运、共同可测见证及积分等号。工程层面的正式验收另外依赖精确版本、独立审阅和对应的严格构建、客户端、测试与公理证据。

## 2. 核读候选

候选 `SliceRectifiability.lean` 的 SHA-256 为 `87c411d1bdf6f188453fecf58b4ed48e8a70c4a5a67b470812d26bed0e84950d`。第一节单独存盘时 SHA-256 为 `f4581b0fa1ac3dfc60d1ab1e9eaf28e304b213976116382ab01c956f20f5a82c`。

| 行与声明 | 逐项判断 |
| --- | --- |
| 31–36，`exists_mem_chart_ball` | 直接从真实坐标覆盖取点，再用欧氏坐标逆映射和 Archimedes 性质选整数开球。无需时刻或紧性。 |
| 40–58，`exists_uniform_chart_radius` | 图为开嵌入，先取每个半径上所有图的开像之并。这是递增有向开覆盖，紧性使某一项已经覆盖 P。放大到闭球保留覆盖。半径只依赖 B，空 P 无需正半径。 |
| 61–67，`exists_lipschitzOnWith_chart` | 复合真实的 C¹ 映射、光滑坐标和欧氏连续线性等价。使用凸且紧的欧氏闭球，符合 Mathlib `ContDiffOn.exists_lipschitzOnWith` 全部假设。 |
| 70–82，`exists_countable_lipschitz_cover` | 对每个 i、r 分别选常数，双向包含得到准确集合等式，不丢去零集。这一行不需要紧性，仍以已给定有限张图的 `SmoothMaterialCover` 为前提。它没有声称每个非紧流形都带这种覆盖。 |
| 86–101，`exists_finite_lipschitz_cover` | 固定目标空间 E 后，量词为先取 r，再对每个 C¹ 映射取一组 K。半径可共用，常数未跨映射或跨时刻统一。这符合有限总面积目标，不能给出时间上的一致质量界。 |
| 106–110，`countablyRectifiable_range` | 有限图与自然数半径两次 `CountablyRectifiable.iUnion`，每块直接使用 `.of_lipschitzOnWith`，参数空间和 n 均精确。 |
| 114–123，`euclideanHausdorffMeasure_range_lt_top` | 由有限覆盖用 `measure_biUnion_lt_top`。每块按 `K^n` 控制归一化测度，仅在欧氏参数空间用 `EuclideanSpace.euclideanHausdorffMeasure_eq_volume` 替换，紧闭球体积有限。未发生无穷转实数、除零或坐标体积偷换。 |
| 137–144，`exists_countable_lipschitz_slice_cover` | 用 `(A.immersion t ht).contMDiff` 实例化真实位置函数。任意合法时刻含端点，B 明示，未要求开时间域。 |
| 148–155，`slice_carrier` | 紧性和 Borel 结构供给 `classicalMaterialCover`，位置像紧且可测。获得事先预期的可整流性，另得全像有限面积。没有假设嵌入、无自交、可测环境平面场，亦未把待证结论打包进前提。 |
| 161–165，`slice_carrier_endpoints` | 对任意 a ≤ b 及 `Icc a b` 上的给定流，显式用两端的成员性，涵盖退化时间段。结论只取可整流性，两端的其他性质可由前条提取。 |
| 172–181，`unit_sphere_carrier` | 在真实单位球面子类型上用 `contMDiff_coe_sphere` 检验静态结果，含 n = 0。没有构造球面流，也没有从该测试推出像的面积数值或重数。 |

## 3. 替代结果和适用范围

- 锁定的 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 的 `Analysis/Calculus/ContDiff/RCLike.lean` 第 163–167 行、`Geometry/Euclidean/Volume/Measure.lean` 第 187–190 行及 Tau Ceti `MeasureTheory/Measure/Haar/Lipschitz.lean` 第 63–68 行、`Geometry/MeasureTheory/Rectifiable/Basic.lean` 第 95–99、127–130 行，候选已直接使用。现有 `ProperImmersedSurfaceSlice.exists_countable_lipschitz_image_cover` 限二维、局部图及另一组结构，不能原样代入任意 n。Tau Ceti 的 `CountablyRectifiable.exists_lipschitzWith_cover` 已假定可整流性，`LocallyLipschitz.ae_countablyRectifiable_preimage` 控制几乎处处的纤维，两者均不能替换本证明。未在本次可检索的锁定源码中找到完整同型现成定理。
- `Metric.iUnion_closedBall_nat` 可替换单张图上闭球穷尽的步骤，但保留开球点覆盖有助于紧性论证。若只为紧情形缩短证明，有限覆盖本身就可经一次 `.iUnion` 得到可整流性，会失去已给图时无需紧性的版本。候选同时保留两条路线合理。
- 静态结果已放宽至任意实赋范线性空间目标和 C¹ 映射。若以后做公共静态接口，可让核心输入仅为坐标复合后局部 Lipschitz，用 `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` 得各块常数。亦可改用任意可数图族，但在有限面积步骤仍须紧性与有限子覆盖。现阶段不建议为此扩大测试工作量。若将静态结果移入主库，宜分离流导入与球面回归客户端，依路线图放在 `GMT/Varifold/Smooth`。

## 4. 独立执行、可见性和结论

使用指定恢复环境、Lean 4.36.0（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）和 `-DautoImplicit=false -DwarningAsError=true`。未运行 Lake，未改动仓库和候选源码。仅在审阅目录生成产物。

1. 对实际候选单文件严格编译，退出 0。将独立消费例作为标准输入追加到原源码，检查 `slice_carrier` 可直接导出任意 U、任意紧 K ⊆ U 上交集面积有限的原接口，退出 0，见 [公理日志](slice-axioms.log)。
2. 独立测试普通 `import SliceRectifiability` 后的两个 `#check` 均得 `lean.unknownIdentifier`，涉及 `LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.slice_carrier` 与 `LeanGeometry.Huisken1990.SmoothMaterialCover.countablyRectifiable_range`。这是 `module` 文件未使用 `public` 的正常行为。改用 `import all SliceRectifiability` 并显式导入依赖，独立消费例通过，所有 11 条声明和消费例的传递公理均只有 `propext`、`Classical.choice`、`Quot.sound`，见 [跨模块公理日志](slice-import-all.log)。
3. 在审阅目录另行严格编译原有 `LeanGeometryTests.FixedTimeSlice`，用 [独立组合测试](SliceJoint.lean) 同时 `import all` 两者。对同一任意时刻、同一实际位置函数，在一个命题中同时得到三条载体性质、连续材料平面、微分像和第一边缘公式。严格检查与 `assert_no_sorry` 通过，见 [联合公理日志](slice-joint.log)。此处候选模块名取独立文件名，将来按仓库路径注册测试时应相应调整导入名。
4. **独立数学意见为通过，范围限上述文件摘要的固定片载体子步骤及回归测试。** 作为私有测试，普通导入不可见符合其用途。若声称已交付公共主库结果，仍缺导出、正式版本、注册与全库构建等验收证据。未核验注册后的仓库提交。完整 M1 及 14.6.2 均为 **NOT READY**，具体缺口如第一节末所列。单文件检查未独立证明恢复依赖的历史构建来源，也没有签发主库验收证书。
