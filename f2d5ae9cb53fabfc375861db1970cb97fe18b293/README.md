# 第一批联合审阅 · 基础几何测度论

[受审源码](https://github.com/FilSid/LeanGeometry/tree/f2d5ae9cb53fabfc375861db1970cb97fe18b293)使用 Lean 4.36.0。[依赖锁](https://github.com/FilSid/LeanGeometry/blob/f2d5ae9cb53fabfc375861db1970cb97fe18b293/lake-manifest.json)和主库数学源码自初评版本 `0a5a969` 起未改动。三名独立 Codex 审阅者各自重建数学目标，检查定义与推导并在最终提交重跑客户端。另有一份[联合用例源码审阅](checks/joint-review.md)基于 `ef9c4c3`，其后两次提交只涉及许可、署名说明及路线图。未取得人类同行评审。

| 主题 | 定义 | 定理 | 独立审阅与证据 |
|---|---:|---:|---|
| 第一变分 | 8 | 6 | [目标](variation/expected.md) · [逐项对照](variation/review.md) · [最终复核](variation/final-review.md) · [证书](certificates/1.md) |
| 密度 | 4 | 7 | [目标](density/expected.md) · [对照](density/comparison-f2d5ae9.md) · [客户端](density/Independent.lean) · [证书](certificates/2.md) |
| 切平面 | 2 | 6 | [目标](tangent/expected.md) · [逐项对照](tangent/review.md) · [客户端](tangent/client.lean) · [证书](certificates/3.md) |

## 用同一数学对象交叉验证

取有限维实内积空间中的线性 m 平面 P 和点 x ∈ P。令 V 为平面提升乘任意正实数 θ。由 [PlaneVarifold](https://github.com/FilSid/LeanGeometry/blob/f2d5ae9cb53fabfc375861db1970cb97fe18b293/test/LeanGeometryTests/PlaneVarifold.lean) 可同时得到

- 权测度是 θ 倍的平面面积，紧集上有限。第一变分随测度缩放，故 V 在全空间静止。
- 对所有正半径趋零，开球质量除以单位欧氏球体积与 rᵐ 的乘积趋于 θ。[二维核对](density/Area.lean)将分母直接化为 πr²。[原子对照](density/Independent.lean)覆盖零维、正维无穷密度和球面上的质量。有限半径时不能无条件互换开闭球。
- 该权测度的平坦切测度重数同为 θ。固定维数时平面和正有限重数均唯一。此处要求所有正尺度趋零的测试函数极限，有限性只需在基点一邻域成立。单位平面示例另证整性，任意正实重数没有相应整性主张。

[错误密度控制](checks/wrong-density.log)把一般 θ 的极限强写成 1，原证明被拒。[半直线边缘与半重直线](tangent/edge.lean)同具密度 1/2，切测度性质却不同。不能仅由密度或锥条件判定单位吹起。本批不主张可求长集几乎处处单位吹起，也未解决小余量转移问题。

第一变分的约定为 δV = −H‖V‖ + νσ。对紧支撑 C¹ 测试场核查可积性，奇异项消失给出全变分的弱曲率表示，法向性另看联合测度。分解推出局部有界性，反向存在及唯一性仍待证明。[反号对照](variation/wrong-sign.log)检验抵消关系。[中心化测试场](variation/centered.lean)在内部原子处为零，导数为恒等，第一变分为 m。故 m > 0 时该原子虽满足域内局部有限条件，却不可能由任意 H 对权测度的积分表示。与[注册测试](https://github.com/FilSid/LeanGeometry/blob/f2d5ae9cb53fabfc375861db1970cb97fe18b293/test/LeanGeometryTests/VarifoldVariation.lean)的非静止性相符。

[固定时间片](https://github.com/FilSid/LeanGeometry/blob/f2d5ae9cb53fabfc375861db1970cb97fe18b293/test/LeanGeometryTests/FixedTimeSlice.lean)的三个证明已进入注册测试。时间可取域内端点，权测度仍按层计数。几乎处处近似切面、嵌入的面积比较及单位重数留给 M1。它们不计入这 33 项。

## 范围与复核

[逐项清单](scope.tsv)取此前 101 个显式名称。10 项仅有旧证，余下 91 项中 A 组全部核对，B–E 共 58 项仍待审。全量比较当前证书时，按预期缺少 68 项。[其余 32 个主库文件](outside-inventory.txt)未进入名称清单，仍需结合[全分支差异](checks/diff.tsv)人工过目。公开转发、同名改写、属性和生成声明均不能靠新增名称排除。最终出证以真实交付范围为准。

[严格构建与公理审计](checks/batch.log)共覆盖 1,537 个模块、23,914 个声明（14,956 个私有），仅见三种标准公理。另见[专项审计和客户端](checks/audit.log)、[原始结果](final-audit/)、[历史证据拒绝及覆盖检查](checks/scope.log)和[整条分支的 Starter 缺口](checks/full-base.log)。本次以已准备好的外部依赖和既有根构建执行出证，关闭 Lake 制品缓存。另用[本地冷构建](checks/local-cold.sh)从 Git 归档重建三个目标、六个注册客户端及其本地依赖，共编译 32 个模块，三个目标的[九项产物](checks/local-cold.log)全部与工作目录一致。[独立 Lean 源码编译](checks/rebuild.log)也通过，直接调用 Lean 未传入 Lake 的模块配置，产物字节不同。完整独立冷构建和线上验证仍待最终冻结。

在可信且干净的 `f2d5ae9cb53fabfc375861db1970cb97fe18b293` 源码检出中准备锁定依赖，设 `E` 为本证据树根的绝对路径。以下命令只重放本批范围，`start` 是初评提交。[重放日志](checks/replay.log)与整个 PR 的通过状态须分开解读。

```bash
D="$E/$(git rev-parse HEAD)"
export LAKE_ARTIFACT_CACHE=false
export LAKE_CACHE_DIR=$(mktemp -d)
lake build --wfail LeanGeometry LeanGeometryTests
bash "$D/replay.sh"
bash "$D/checks/local-cold.sh"
```
