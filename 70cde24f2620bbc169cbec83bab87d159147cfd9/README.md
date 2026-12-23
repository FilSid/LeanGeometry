# P6 第二批联合审阅 · 吹起、平面与测度模型

审阅版本 `70cde24f2620bbc169cbec83bab87d159147cfd9`，上批 `f2d5ae9`，全分支差异基准 `2b22c85`。工具链为 Lean 4.36.0，[锁定输入](checks/locks.sha256)未改。三个独立 Codex 审阅者分别重建目标、检查证明、在干净提交验证实际客户端。另一名独立 Codex 审阅者核查历史差异。尚无人类同行评审。九份无签名证书仅覆盖本版 B、C 两组，**全分支 NOT READY**。

## 同一几何对象上的区别

令 P 是 m 维平面，v 为 P 内非零向量。在原点比较沿 v 截出的闭半平面与面积权重为 1/2 的完整平面。前者面积密度为 1/2，后者通过投影模型测得的下密度也为 1/2。后者有重数 1/2 的平坦吹起，前者在任何 m 维平面上都没有正有限重数的平坦吹起。因此两个空间权测度不同。[联合证明](clients/HalfVsWeighted.lean)直接比较同一 P、同一点和同一归一化。上一批的直线例子在这里推广到所有允许这种 v 的维数。

- [边缘](blowup/edge.lean)满足 PaperLib 的锥条件，开球和闭球两种密度都为 1/2。这是逐点反例，不否定几乎处处的主张。一般连续性窗仍须检查极限测度的边界零测性。[零维](blowup/apex.lean)时原点有质量，严格外锥排除顶点，非严格外锥计入它。仓库的 TangentConeCompat 测试用局部计数补齐零维。公开桥接定理仍要求正维，未声称覆盖 GMT-stack 对一般 Radon 测度的原文。
- [算子作用与测度往返](models/Joint.lean)验证 OpenGA 和 PaperLib 的无向平面保持投影算子、值域与算子范数距离。Ilmanen 曲面模型限于二平面。参数平面换范数只需要双 Lipschitz，不能据此保留逐点距离或同一 Lipschitz 常数。新证明按原参数域重写覆盖，域外填零，每片图像可保持不变。公开命题只比较覆盖存在性。[正面积切片](models/Group.lean)位于 ℤ × ℝ²，旧接口[无法实例化](models/before-general/Group.log)。[无实数倍结构的见证](models/GroupInputs.lean)是 (1,0) 没有一半。
- [同点正交直线](varifold/TwoPlanes.lean)给出相同空间权重，非零向量只对其中一条法向。投影后的联合测度足以分辨二者，空间边缘测度做不到。没有声称任意算子值测度都由平面推出。[去点开域](varifold/Domain.lean)说明仅对域内测试场变分为零并不保证质量集中于域内。[带权平面](varifold/Weighted.lean)验证非整权与密度、静止性的相容性。静止性在转换像上双向成立，正交曲率只验正向。[积分核对](varifold/OpenSupport.lean)在开集可测的假设下成立，密度等其他结论保持各自假设。

## 证据与适用范围

|主题|独立记录|主库证书及声明数|
|---|---|---|
|B 吹起、密度与锥|[目标](blowup/expected.md) · [复核](blowup/review.md) · [最终检查](blowup/final.log)|[密度 3](certificates/1.md) · [半平面 6](certificates/2.md) · [锥 1](certificates/3.md)|
|C 平面与覆盖|[原审](models/comparison-original.md) · [推广](models/comparison-general.md) · [最终检查](models/comparison-final.md)|[PaperLib 3](certificates/4.md) · [曲面 3](certificates/5.md) · [可求长性 1](certificates/6.md)|
|C Varifold|[目标](varifold/target.md) · [复核](varifold/final-review.md) · [客户端](varifold/final-clients.log)|[联合测度 5](certificates/7.md) · [曲率 1](certificates/8.md) · [静止性与密度 7](certificates/9.md)|

[声明清单](scope.tsv)按定义模块与实际名字核对。共 4 定义、26 定理，30 项无重复。`4073621` 去掉可求长性比较中实向量空间和有限维两个实例，`a8f5500` 把曲率桥接的 Borel 条件放宽为开集可测，法向性和测试积分条件均保留。两个公开名称不变。依赖类型类推断的原有客户端通过。显式用 `@` 逐位置提供原实例的外部调用可能需要修改。`0c33c76` 只扩大测试，`70cde24` 更新来源索引与研究次序。`264de5e` 依项目方确认说明全部原创贡献按 Apache 2.0 授权，第三方保留其原有条款。

[完整构建、注册测试、公理审计](checks/batch.log)使用已有开发构建目录，关闭 Lake 制品缓存。1,537 个主库模块含根入口，23,914 项声明含 14,956 项私有声明，仅三项标准公理。[专项检查](checks/audit.log)覆盖 9 个单独的 Lean 进程、Starter 源文件和 15 个独立知识入口。另见[工作流测试](checks/unittest.log)与[仓库技能检查](checks/skills.log)。[独立目录的定向批编](checks/local-cold.log)隔离本库、仓内兼容包和制品缓存，复用既有外部依赖。9 个受审模块和 8 个直接相关测试的公开、私有及语言服务产物共 51 份与开发目录逐字节相同。这些观察不能代替全分支独立批编及来源核实。

## 继续验收

[历史复核](history/README.md)逐项处理 32 个清单外文件。静态 101 项中先前 10 项、A 组 33 项及本批 30 项各自有过精确版本记录。下一批先审 D 组整 Varifold 与平面 13 项，再审 E 组 Brakke 流 15 项。旧版 [48 个声明的客户端观察](history/historical.log)仍可复现，其中 [5 项](history/extra.tsv)在 101 项之外。最终冻结时应按实际交付逐一核对这五项和历史转发，不机械累加。

[范围对照](checks/scope.log)逐份删除九证中的一份，均拒绝且只报告相应缺项。两个旧版本的证书均不能用于本版。仅用本批覆盖整个清单时还差 71 项当前证据，含 43 项历史审阅和 28 项待审。[完整分支差异](checks/diff.tsv)涉及 261 个路径，当前还缺 Starter 独立报告及配套日志。尚未开展真实 PR、合并版本 CI、异机中断恢复、P6.4 效率实验或正式发布。按开发树 roadmap/README.md 继续，LG4 留在合并后。

## 恢复与复核

在对应源码提交的干净可信检出中准备锁定依赖，E 设为解出的证据目录绝对路径。先核对根清单和输入，再重放本轮相对上一轮的证据。`replay.sh` 读取九个 JSON 和九份证书，需 jq。可直接复查联合证明。

```sh
(cd "$E" && sha256sum --quiet -c SHA256SUMS)
W="$E/$(git rev-parse HEAD)"
sha256sum -c "$W/checks/locks.sha256"
lake build --wfail LeanGeometry LeanGeometryTests
bash "$W/replay.sh"
lake env lean -DautoImplicit=false -DwarningAsError=true --stdin < "$W/clients/HalfVsWeighted.lean"
```

[原检出重放](checks/replay.log)和[从 Git bundle 新克隆后重放](checks/recover.log)均通过。后者使用新建的构建目录、私有空缓存和原机已准备好的上游，不依赖先前的 Beam 会话。重建方法见 [recover.sh](checks/recover.sh)。历史辅助脚本含当时的工作区路径，供核查实验过程使用。独立复核优先用上述命令。证据分支独立于源码树，提交哈希与实际归档请另存。
