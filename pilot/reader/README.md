# P6.2–3 独立读者复核

**静态恢复通过。正式合并仍为 NOT READY。** 2026-12-23 UTC 16:55:18 开始，只读已下载的 Git 库、证据导出和公开上游。未继承旧研究聊天或读取原工程。首次查阅中同时见到源码与证据说明，不能据此估计无提示查找耗时。所有操作在独立目录中进行，未运行 Lean 或 Lake。

## 如何重做

在本目录运行以下命令。参数分别为含三条远端引用的恢复仓库和证据导出的路径。缺省值为相邻的 recovered 和 snapshot。需要 Git、GNU coreutils、Bash、Python 3.11+、jq 及 tar。后两条还需 curl 和公开网络。每次新建临时目录。原始记录见 [静态恢复](restore.log)、[原文](public.log) 和 [迁移](migrations.log)。

```bash
bash restore.sh ../recovered ../snapshot
bash public.sh ../snapshot
python3 -B migrations.py ../recovered ../snapshot
```

|角色|提交|
|---|---|
|比较基准|2b22c85444be823e052204b37bd1d9298de13c69|
|受审源码|f919e7f61f1fae4f7d07147ffc618a57dd9202ae|
|受审证据|b69f52c3292e2a958bca31bde1a04c6713e31c1b|
|开发树|2173b9e75bf482a6f8d441514309a97cc5674baa|
|最新证据|6f00d7545ccb92cb8e6bdca5033fa4c3c9674d12|
|独立断点|5add7ee93f56201e39d7fdb7827ec9896fe3961b|

16:56:43–52 从已下载库的三条引用向空库抓取完整相应历史，未用外层 bundle。仅在副本中固定旧审计所需的历史引用。Git 严格检查、两次导出、两份根清单通过。新导出 583 个文件全部与 Git 树的路径、模式和内容一致，亦与提供的导出目录逐文件相同。旧 487 项中除两份根索引外均未变。首次试跑 16:56:29 已复现历史审计，附加的依赖名比较因未处理 Lean 标识符 «cslib-frontier» 的引号失败。按历史审计的规则规范化该名称后，从空目录完整重跑成功。

历史复核输出及 184 行跨版本映射与存档逐字节一致。四版共 44 份主库证书、2 份 Starter 报告。末版 26 份主库证书对应预先锁定的 101 项和 5 项归属或复用检查，另有 Starter。旧版与末版有重叠。开发树主库和锁未变，但新增私有测试，旧证书限原提交。82 份 Markdown 的 2,221 个可解析本地链接及 733 段行号抽查均复现。未核标题锚点。

16:57:00–02 按提交取回 GMT-stack 两章及 PaperLib 六份源码，摘要吻合。在临时解包副本补入 brakke-flow.tex 后，最早清单由 253/254 达到 254/254。16:57:48–52 从正式上游两版恢复迁移实验所用的 12 份旧文件和 36 份新文件，48 个 Git blob 身份全部吻合。该混合树的补丁及本库四项候选迁移分别通过 git apply --check，未应用或编译。

## 接续位置和已知边界

LeanGeometry 在一个主 Lake 包中按数学主题提供可复用结果。静态 GMT 与光滑几何分开，弱 MCF 使用静态 GMT。Imports 暴露锁定上游，LeanGeometry/Compat 证明模型间的转换，根目录 compat 处理构建。PaperLib 按需导入。论文目录追踪原文与更正。Tosatti–KAWA 及 QinBridge 单独构建。见源码的 docs/architecture.md、docs/knowledge-map.md 和 roadmap/gmt-and-mcf.md。

- 原文 GMT-stack 14.6.2 要求光滑闭嵌入流给出积分 Brakke 流，且积分不等式取等号。历史 FixedTimeSlice.lean 已给出材料切平面与权测度公式。真实克隆的断点内证明与 slice/SliceRectifiability.lean 完全相同，RESUME.md 也相同。紧材料流形各时刻含端点的像为 Borel、可数可求长且归一化面积有限。后续已用该时刻单射性把平面降到像上连续的环境 Borel 场。整合测试与 clients/Integrated.lean 逐字节相同，包含断点主体和 handoff/new/AmbientSlicePlane.lean 的证明，已在测试入口注册。
- M1 的下一缺口是嵌入的面积公式。图测度仍以位置推前的诱导面积为底，浸入可能重叠计重。直接换成像上 Hausdorff 测度的重写失败只说明缺过渡。重数一、单位吹起与光滑切平面一致、时空联合可测、曲率与输运直至完整比较均待核实。P6.4 的微小面积损失下单位切平面转移只留题面。
- 半平面边缘有锥条件、密度 1/2，排除了逐点逆命题。半权整平面在正长区间恒定时不满足积分性，若仅初时保留、随即消失则允许。单位线性超平面消失与反向跳跃排除已有公开结果，任意正整数重数消失见测试，仿射平移未完成。见 TangentConeCompat.lean、BrakkeMultiplicity.lean 和 papers/GMT-stack/README.md。
- Huisken 有法向的精确单调公式与允许切向速度的半开时间一般流终时密度各有适用条件。Q 值函数已有迹极小元、内部 Hölder 正则性和奇异集结果。Ilmanen 只验收了 0 < ε ≤ 1 的订正定理 3，定理 1 的单层极限尚待共同子列。KAWA 大 Hölder 空间的平移反例针对一般推理，具体残差在有限紧图上已有估计，仍缺背景范数比较。

## 错误副本和未覆盖项

逐份删证 44 次、混用旧报告 19 次、错 Starter 日志与错入口均检出。若从余下 JSON 反推范围，删去评审及证书可使 33 项缩至 19、30 项缩至 23 且局部检查通过。同步删清单行或加重复证也可能通过摘要检查。故须比较固定范围及可信 Git 树。断点截短 120 字节后 bundle verify 通过，真实克隆报 early EOF，完好副本真实克隆和 fsck 通过。

当前结果只证明指定材料可恢复和静态对应。未核实远端提供者身份、物理换机、长期独立保管、历史二进制来源、全库重编、证明真实性、全部旧草稿或真实 PR 和 CI。两个上游检查脚本只用于临时恢复，第三方源码不随本报告分发。
