# 几何分析研究进度

截至 2026-12-02，项目处于基础设施阶段，已登记的文献定理为 **0 项**。下一步是选定首篇文献及具体定理，记录版本和原文位置，再提交 Lean 陈述供审阅。

## 建库基线

两个既有样例用于复现构建、检查公共导入和读取公理依赖。样例可从 `import LeanGeometry` 访问。

| Lean 声明 | 验证内容 | `#print axioms` |
| --- | --- | --- |
| [LeanGeometry.undoUnitHorizontalTranslation](../LeanGeometry/Smoke.lean) | 整数格点横移一步再移回原处 | `propext` |
| [LeanGeometry.dist_le_two_mul_of_mem_closedBall](../LeanGeometry/ClosedBall.lean) | 同一闭球内两点的距离不超过两倍半径 | `propext`、`Classical.choice`、`Quot.sound` |

在仓库根目录运行 `lake build --wfail` 和 `lake test` 可复现编译与接口测试。分别执行 `lake env lean LeanGeometry/Smoke.lean` 和 `lake env lean LeanGeometry/ClosedBall.lean` 可重查上表的公理输出。[接口测试](../test/LeanGeometryTests.lean)

## 文献结果的记录格式

每个文献结果在此文件中建立一条可追溯记录。陈述审计可标记为待审、已确认或待复审，证明状态可标记为待证明、已编译或已复核。

| 字段 | 记录内容 |
| --- | --- |
| 研究目标与来源 | 数学问题，文献版本、精确页码和定理或公式编号 |
| Lean 声明 | 模块路径、完整导出名及对应的提交或 PR |
| 陈述审计 | 假设、定义、量词和常数依赖的核对结果，审阅者与审阅记录 |
| 证明与依赖 | 证明状态，关键 Mathlib 引理及项目内前置结果 |
| 验证证据 | 构建和测试命令、实际公理列表及证明复核意见 |
| 开放问题 | 与原文的差异、未完成的证明义务以及下一步 |
