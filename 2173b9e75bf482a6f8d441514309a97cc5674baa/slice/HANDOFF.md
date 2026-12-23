# 14.6.2 M1 · 固定时刻切片

从 [P6.2](https://github.com/FilSid/LeanGeometry/blob/f919e7f61f1fae4f7d07147ffc618a57dd9202ae/roadmap/README.md#p6-integration-and-recovery)、[M1](https://github.com/FilSid/LeanGeometry/blob/f919e7f61f1fae4f7d07147ffc618a57dd9202ae/roadmap/gmt-and-mcf.md#first-joint-theorem) 和 [已登记的测试](https://github.com/FilSid/LeanGeometry/blob/f919e7f61f1fae4f7d07147ffc618a57dd9202ae/test/LeanGeometryTests/FixedTimeSlice.lean) 恢复。源码 `f919e7f61f1fae4f7d07147ffc618a57dd9202ae`，对应 [历史记录](../../f919e7f61f1fae4f7d07147ffc618a57dd9202ae/README.md)。按源码所引 GMT-stack `6d830a85` 的命题分解推进，未独立重审原文。

[SliceRectifiability.lean](SliceRectifiability.lean) 对任意材料覆盖和 C¹ 映射证明整像精确等于可数个 Lipschitz 闭球像的并。先用 `EuclideanSpace.equiv` 转换材料坐标的上确界范数，再用 `ContDiffOn.exists_lipschitzOnWith` 和 TauCeti 的可求长性定理。紧时在材料流形上从递增开球像覆盖选出一个半径，故所有映射可共用有限多个球，常数依映射而定。球上归一化 Hausdorff 测度等于体积，Lipschitz 像估计给出有限总面积。

`GeneralSmoothFlow.slice_carrier` 对紧的 Borel 材料流形、任意 `t ∈ I` 证明整个位置像可测、可数 n 可求长且 `μHE[n]` 有限。只用固定时刻的 `A.immersion t ht` 取得正则性。实测闭区间两端（允许两端相等）及任意维静态单位球面的嵌入，未构造球面流。

**重放**　在本轮隔离依赖就绪时运行 `bash /workspace/P62/slice/replay.sh`。该脚本使用同级 `fresh/env` 和 `fresh/leanpath`。移机可在锁定依赖和所需导入就绪的源码目录直接运行 `lean -DautoImplicit=false -DwarningAsError=true /path/to/SliceRectifiability.lean`。见 [严格重放记录](replay.log)，11 个定理仅依赖 `propext`、`Classical.choice`、`Quot.sound`。客户端独立于库，未执行整库验收或提交。

**UTC 2026-12-23**　16:06:40 启动，16:06:57 定位，16:09:16–19 重放原测试，16:10:08 新客户端首次全通过，16:10:46 增强有限覆盖的量词后通过，16:11:06–13 重放两项并核查公理。

**下一步**　嵌入时证明位置推前等于 `μHE[n]` 限制到像。先用 `LinearMap.normDet_sq_eq_det_gram` 对齐欧氏坐标下 Jacobian 与 [材料 Gram 密度](https://github.com/FilSid/LeanGeometry/blob/f919e7f61f1fae4f7d07147ffc618a57dd9202ae/LeanGeometry/Huisken1990/InducedMeasure.lean)，再试 TauCeti 的 `restrict_map_withDensity_normDet_fderiv_eq_euclideanHausdorffMeasure` 并按 `inducedMeasure_restrict` 拼合。一般浸入仍可计重。本实验未得重数一、切平面识别或 Brakke 流结论。
