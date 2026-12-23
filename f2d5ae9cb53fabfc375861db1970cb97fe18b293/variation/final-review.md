# 最终复核

**通过。** Codex first_variation_a 独立评审 Hong-Rui 的 [FirstVariation.lean](https://github.com/FilSid/LeanGeometry/blob/f2d5ae9cb53fabfc375861db1970cb97fe18b293/LeanGeometry/GMT/Varifold/FirstVariation.lean) 全部 14 个公开声明。精确提交为 `f2d5ae9cb53fabfc375861db1970cb97fe18b293`，判定记录为 [variation.json](../reviews/variation.json)。

比较 [初评](review.md) 的 `0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b` 与本次提交，库、兼容包、工具链、依赖锁、源文版本均未改变。初评逐项论证继续适用。检查了全量差异，新增的固定时间片测试只涉及平面场和位置推前。新增的两个相关测试逐行核对并严格复跑。

- [局部原子](https://github.com/FilSid/LeanGeometry/blob/f2d5ae9cb53fabfc375861db1970cb97fe18b293/test/LeanGeometryTests/VarifoldVariation.lean#L25-L43) 在内部闭球设置截断。场在 x 附近等于恒等映射，所以原子取样得到投影迹 m。只有 m > 0 时才据此否定平稳性。
- [同一加权平面](https://github.com/FilSid/LeanGeometry/blob/f2d5ae9cb53fabfc375861db1970cb97fe18b293/test/LeanGeometryTests/PlaneVarifold.lean#L22-L45) 用 θ > 0 同时缩放权重、密度和切测度。由权重投影与缩放交换以及积分随测度缩放，内部紧集有限性和平稳性保持。该例未从非整数重数推出整性，未将过原点的平面结论扩大到平移平面。
- 另一份独立的 [中心化测试](centered.lean) 证明此原子确实满足 IsOn，且对任意 H 均不满足 HasMeanCurvatureOn。用截断场 b(y)·(y−x)，导数在原子处为恒等，场在原子处为零，故完整恒等式将要求 m = 0。这不证明原子具有局部有界变分或存在奇异分解。

[最终日志](final.log) 由 [final.sh](final.sh) 及 [centered.sh](centered.sh) 顺序产生。窄导入、两个库测试与中心化测试均退出 0。14 个传递公理列表与初评相同。错符号对照退出 1，日志中的消项失败正是其预期结果。仅作独立数学判定，正式签发仍取决于主审对相同提交的完整验证。
