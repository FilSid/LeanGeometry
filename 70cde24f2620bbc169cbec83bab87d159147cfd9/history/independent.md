# P6.1 清单外 32 份主库文件的独立复核

基准 `2b22c85444be823e052204b37bd1d9298de13c69`，目标 `70cde24f2620bbc169cbec83bab87d159147cfd9`。范围为 `../outside-inventory.txt`，SHA-256 为 `590c492050e62409c449ce8549fbbdedf24fa729fd323250f8b9e348d91fca9e`。直接读取两个 Git 树和中间提交，以 `git diff -U0`、`git show`、`git log --stat`、逐段字符串比较及公开导入闭包交叉核对。32 份中新增 22 份、改动 10 份。

**未发现遗漏的新公开数学声明或实质改写的公开定义、假设、结论或证明源码。** 不能一概归为转发。确有四处私有证明替换，且历史上有七项公开结果从清单外文件转入清单内。

| 最终文件分类 | 数量 | 复核结果（省略 LeanGeometry 前缀） |
|---|---:|---|
| 仅模块头、导入和注释 | 21 | Compat.Varifold.Density、GMT、GMT.MeanCurvatureFlow 下 GeneralFlow / MaterialVariation / VectorTransport、GMT.QValued 及 Compactness / Dirichlet / Frequency / Lipschitz / Regularity / SingularSet / Trace、GMT.Varifold 及 Surface、Geometry.Submanifold 下 CurvatureEstimate / Variation、Ilmanen1995、MeanCurvatureFlow 下 Brakke / Brakke.Shrinker / TangentFlow.UnitComponents |
| 仅更换导入路径 | 3 | GMT.MeanCurvatureFlow 下 GaussianTransport 和 VectorClosedVariation 公开导入新 MaterialVariation，GeneralGaussianMonotonicity 私有导入新 VectorTransport |
| 移出两个声明并公开导入新位置 | 1 | Huisken1990.ClassicalFlow |
| 接收旧声明 | 5 | Geometry.Submanifold.MaterialCover、Geometry.Submanifold.Variation 下 MaterialVariation 和 VectorTransport、MeanCurvatureFlow 下 Basic 和 Material |
| 仅替换私有证明 | 2 | Ilmanen1995.FixedGaussianChartVariation 和 Ilmanen1995.VectorFirstVariation |

## 迁移和历史同名核对

- `4adfedb` 从 ClassicalFlow 迁出 `Huisken1990.SmoothMaterialCover` 和 `classicalMaterialCover`。两个声明整体逐字相同，包含有限坐标数、开嵌入、光滑图和光滑左逆，以及从 `exists_materialCoordinates` 取见证的全部定义正文。
- 旧 GeneralFlow 拆出 `GMT.MeanCurvatureFlow.GeneralSmoothFlow` 及其命名空间下的 `@[expose] inducedArea` 和八条定理。结构体和完整命名空间分别逐字相同。每个规则图上限制法向投影，允许切向速度。面积仍由所选覆盖对实际位置取诱导测度。类型、结构字段顺序、局部记号、命名空间和公开属性均保留。与 `papers/GMT-stack/README.md` 第 103 行一致。
- 两份 Variation 文件在 `4adfedb` 与基准旧文件各自逐字相同。新提交仅改下述私有证明。两条公开定理的原名、完整陈述和证明保留。实际使用见 `VectorClosedVariation:74`、`GeneralGaussianMonotonicity:145`、`GeneralInitialFlow:66`、`ClassicalFlow:231`。
- `5d7be8b` 在两份 Variation 和两份 Ilmanen1995 中各改一条私有 `continuous_mul_of_tsupport_subset`。四个旧证明逐字相同，四个新证明也逐字相同，声明及各自的 `omit` 不变。用乘积在开集上的连续性和 `tsupport_mul_subset_left.trans hSupport` 得全域连续性。将旧证明替换后四份文件与终点逐字相同。另两条同名私有 `integral_cutoff_divergence_on_open` 各自保留。公开调用者另见 `NormalizedGaussianFirstVariation:307`、`LocalGaussianChart:95,202`、`BrakkeTestSlope:119`。
- `38a18a5` 中 Compat.Varifold.Density 的七条证明在 `f5fe071` 转入 Compat.Varifold.Stationary。把旧文件导入 FirstVariation 改为 FirstVariation.Basic 后与终点 Stationary 全文相同。应在 Stationary 计入质量比、下密度、平稳性正向与等价、单调性、密度存在及有限性，不能以最终 Density 为转发而遗漏或重复计数。
- 无新增显式实例、全局记号、派生、属性或公理。两结构的声明、字段和类型类参数保持原样，未见新增自动生成声明的源码依据。模块归属与私有全名可变。逐一核对两个版本编译后生成的声明、隐式实例和证明项仍需双版本环境。

## 导入与检查边界

沿 `public import` 逐边遍历，项目外模块止于首个外部节点。GMT.QValued 直接导入从 479 降为 75，保留全部旧公开闭包。另查根文件 LeanGeometry.lean，旧公开闭包也无缺失。GaussianTransport 与 VectorClosedVariation 的闭包以新路径替代旧 MaterialVariation，旧路径仍可单独导入。此为源码图检查，未据此断言编译后环境完全相同。

以现有构建产物和 `LEAN_PATH=$(cat /workspace/P6-BC/leanpath) lean --stdin` 查询 14 个迁移声明及三条额外调用定理，退出码 0。17 项均且仅列出 `propext`、`Classical.choice`、`Quot.sound`。未重建依赖，未独立验证缓存与源树逐项对应，未执行全量验收或对原论文重新定理审计。

<details><summary>可复查的 Lean 查询</summary>

```lean
import LeanGeometry.GMT.MeanCurvatureFlow.GeneralFlow
import LeanGeometry.GMT.MeanCurvatureFlow.MaterialVariation
import LeanGeometry.GMT.MeanCurvatureFlow.VectorTransport
import LeanGeometry.Ilmanen1995.FixedGaussianChartVariation
#print axioms LeanGeometry.Huisken1990.SmoothMaterialCover
#print axioms LeanGeometry.Huisken1990.classicalMaterialCover
#print axioms LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow
#print axioms LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.inducedArea
#print axioms LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.normal_velocity_chart
#print axioms LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.smooth_chart_position
#print axioms LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.smooth_material_position
#print axioms LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.chart_position_fderiv_injective
#print axioms LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.chart_tangent_linearIndependent
#print axioms LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.material_velocity_eq
#print axioms LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.smooth_chart_velocity
#print axioms LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.continuous_velocity
#print axioms LeanGeometry.GMT.MeanCurvatureFlow.firstVariation_material_with_cutoff
#print axioms LeanGeometry.GMT.MeanCurvatureFlow.hasDerivAt_integral_chartArea_of_vector_velocity
#print axioms LeanGeometry.Ilmanen1995.hasDerivAt_integral_chartArea_of_normalized_vector_mcf
#print axioms LeanGeometry.Ilmanen1995.firstVariation_vector_with_cutoff
#print axioms LeanGeometry.Ilmanen1995.hasDerivAt_integral_chartArea_of_vector_mcf
```

</details>
