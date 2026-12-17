# Ilmanen 1995 · S51-M1 移植复核

> **Next migration.** Formalization remains in progress. Resume research after
> the architecture work. Follow the [six-step plan](../roadmap/README.md#gradual-ilmanen-migration)
> for subject imports, compatibility, extraction, migration, testing and naming.
> The historical comparison below remains tied to its original commits.

本页固定 R50 复原树、R51 移植提交和 R52 交接提交。核对对象是三者之间的声明与适用范围。论文定理 1、2、4 各自还缺哪些数学步骤，见[研究记录](research-progress.md)。核对移植不构成对完整文献定理的认证。

## 来源与复原边界

| 快照 | Git 依据 | Lean | Mathlib |
| --- | --- | --- | --- |
| R50 | 在 [C2](https://github.com/FilSid/LeanGeometry/commit/1d5b090a1a077300c95c2a60db07815d7dd20863) 上复原的树 `cf9457abaefe8c218223a21763122ad5551f5ecf` | 4.35.0 | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| R51 | [e5193b7f2cea1d15e5dc74c5c9a7c43f769710fd](https://github.com/FilSid/LeanGeometry/commit/e5193b7f2cea1d15e5dc74c5c9a7c43f769710fd) 的父提交为 `3c10786a2b51eedcb78de251fd66b17dc396a35d` | 4.36.0 | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| R52 | [f033c9db3ead20591d95fa4820be4c47d3771b08](https://github.com/FilSid/LeanGeometry/commit/f033c9db3ead20591d95fa4820be4c47d3771b08) 的父提交为 R51 | 4.36.0 | 同 R51 |

按交接所指的私有 R50 备份，在干净的 C2 上按「第五十轮 指定子列」一节的复原程序操作。按清单对 128 个文件逐一取代码块内的 UTF-8 字节并核对 SHA-256。依原顺序拼接 9 个 diff 块，得到 SHA-256 `e306f635e1f266c3c33cf6c929e3097089e917728e861075565e4454dd349c5b`。`git apply --check --whitespace=error-all` 通过后用同一空白策略应用。以独立索引执行 `git write-tree`，对 C2 共 151 个变动文件，26,248 行增加，39 行删除。R50 的证据止于这份备份复原树，没有可指认的原作者 R50 提交。仓库不含私有备份；没有备份时只能复验 R51 和 R52 的一侧及表内散列，无法独立复原 R50。

## 对照范围

[逐项清单](ilmanen-migration.tsv) 的主键是完整 Lean 名。每行列出三版模块及声明行，`-` 表示该编译常量无源码位置。`root` 标记 [R51 公理客户端](https://github.com/FilSid/LeanGeometry/blob/e5193b7f2cea1d15e5dc74c5c9a7c43f769710fd/test/independent/IlmanenFlowAxioms.lean) 的 28 项，`source` 为其余有源码位置的声明，`dependency` 为类型、定义体和构造器递归引用的其他项目声明。没有把局部记号和自动生成的证明辅助项重复计作手写数学声明。依赖行中的 `unprobed` 表示没有对其单独运行公开导入探测。

`Export.lean` 从非模块客户端读取公开与私有环境。比较项包括声明种类、可见性、宇宙参数、完整类型（含隐式参数、类型类参数、绑定方式及次序）、定义体和归纳类型的构造器名与类型。保留常量引用、数字、层级和绑定者名称，删去表达式元数据，用 de Bruijn 索引记录绑定出现。逐层散列的编码见 `audit.py`。证明项不参与类型相等判定，另用构建和传递公理审计检查。追踪 `LeanGeometry` 内的依赖，排除无关的 `GMT.QValued`，外部库以锁定版本和表达式中引用的常量为界。这里不声称 Lean 内核或所有上游定义跨版本逐字相同。

## 源文件和直接导入的差异

两次相对于各自基线均增加相同的 8 条总入口导入、28 条 `assert_no_sorry`。`test/LeanGeometryTests/IlmanenFlow.lean` 字节一致。R51 新增独立公理审计。R50 新增的 145 个 Ilmanen 模块中有 129 个原样保留。其余 16 个差异如下。

| 模块 | 迁移处理 |
| --- | --- |
| `C1TangentGraphMetric` | 严格导数、非负范数和测度数乘 |
| `CurvatureSliceZoomTransport`、`MaterialCurvatureRadonMeasure`、`ParabolicMeasure`、`ProperAnnularRadius` | 测度数乘求值 |
| `ImmersedChartAreaFormula` | 测度数乘、有限维子空间闭性、无穷和比较 |
| `ImmersedTransverseOverlap` | 反证步骤中的否定处理 |
| `LowDefectSurfaceSlice`、`MaterialFirstVariationTotalVariation` | 扩展范数的调用 |
| `MaterialFiberCounting`、`MaterialProjectionAreaBudget` | 可和性、不交化与可数并求和 |
| `ProperAnnularCurvature` | 公开导入改经 `ProperAnnularKernel` |
| `SeamArclengthDiameter`、`StationaryConeEquality` | 无穷和比较、数乘和逆否推理 |
| `SurfaceVarifold`、`WeakShrinkerRadialMonotonicity` | 紧性实例推断与显式类型标注 |

R50 还编辑过定理 3 的两个文件。R51 保留 main 的两份原文件，把新增的两个**公开**引理移到 `ProperAnnularKernel`。全名的共同前缀为 `LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.RadialCoareaKernel`。

| 名称 | R50 的定义模块 | R51、R52 的定义模块 |
| --- | --- | --- |
| `ae_regularBall_curvature_upper_bound` | `ProperLocalCurvatureEstimate` | `ProperAnnularKernel` |
| `weighted_curvatureEstimate` | `SharpMaterialRadialAbsorption` | `ProperAnnularKernel` |

### 核对结果

* R50、R51、R52 的 819 项手写声明按全名一一对应，包括原有两个文件中的 4 项基线声明。其余 815 项中 673 项公开，142 项私有。继续追踪 173 个项目依赖，共 992 行。三方声明种类、私有标记、宇宙参数和构造器清单一致。
* 992 个完整类型中 943 个的表达式散列原样相同。151 个定义体中 148 个原样相同。R50 至 R51 有 49 个类型和 3 个定义体需要解释，共涉及 51 行。R51 至 R52 这 992 行的类型和定义体均原样相同。表内 R50/R51/R52 列省略了模块前缀 `LeanGeometry.Ilmanen1995.`，其余模块保留全名。散列列以每个声明的类型、定义体和元数据为单位，不包含模块位置。R50 散列与 R51 一致时最后一列填 `-`。
* R50 至 R51 仅有下表中的变化，脚本遇到其他差异即以非零状态退出。对命名集合运算、对称差和范数，另在两版 Lean 执行了相同的[定义展开测试](../scripts/ilmanen_migration/Notation.lean)。每项均由 `rfl` 验证。没有发现新增前提、替换几何对象、改变量词、常数或范围的情况。
* 28 项验收声明中，21–25 五项的类型涉及 `inter`，其中 23、25 还涉及 `setMax`。第 16 项类型相同，定义体涉及 `inter`、`union`、`hygiene`。另外两份有差异的定义体是 `S.projectionBaseOffSeamsAndSphere` 和依赖 `LeanGeometry.Huisken1990.backwardGaussian`。后者随 main 迁移到 `LeanGeometry.MeanCurvatureFlow.Gaussian`，旧的 Huisken 模块转发导入，数学公式保留。

| 表内标识 | 差异及检查 |
| --- | --- |
| `inter`、`union` | `Inter.inter`、`Set.instInter` 和 `Union.union`、`Set.instUnion` 分别改用 `Min.min`、`Set.instMin` 和 `Max.max`、`Set.instMax`。两版成员条件分别化为合取与析取。 |
| `setMax` | `symmDiff` 中的集合上确界实例从完全原子布尔代数的投影链改为 `Set.instMax`。核对整个实例链、集合元素类型和层级，在两版均归约为两个差集的并。还涉及私有 `sheetSide_error`。 |
| `eNorm` | `S.localFirstVariation_variation_le` 中 `ENorm.enorm` 改名为 `ENorm.eNorm`。赋范群上的值仍为非负实范数到扩展非负实数的嵌入。 |
| `hygiene` | 宏生成的绑定者名中模块或卫生编号不同。名称主干、绑定种类、参数类型、出现位置等其余结构仍需逐项匹配。 |
| `same`、`-` | 原始表达式散列一致，或该项无待比较的定义体。若同一表达式有多类差异，用 `+` 相连。 |

### 调用范围

三版的 676 个公开源码声明（含基线的 3 个）均通过显式导入所属模块的 `#check @全名`。单独导入 `LeanGeometry` 时三版均可调用 634 个，包含全部 28 个验收项。另 42 个需引入更具体的模块，分布为 `ParabolicCurvatureBallEnergy` 13 项、`FiniteSeamBallCover` 9 项、`MaterialCurvatureBallLIntegral` 7 项、`CurvatureSliceZoomTransport` 6 项、`AnnularTrackProper` 3 项、`RegularPlanarLevelNull` 2 项、`OpenSeamComplement` 1 项和 `MaterialCylinderEnergy` 1 项。逐项见 `access = module`。这里的计数是对历史提交的测试。

另测只导入 `ProperLocalCurvatureEstimate` 或 `SharpMaterialRadialAbsorption` 的客户端。前者在 R50 可见两条迁出引理，后者可见 `weighted_curvatureEstimate`。R51 和 R52 这两个旧导入都不再提供迁出的引理。使用它们的 R50 单模块客户端需要增加 `import LeanGeometry.Ilmanen1995.ProperAnnularKernel` 或从总入口导入。两条引理在 R51、R52 均可由总入口调用。这个差异不能省略为“所有导入路径不变”。

## 28 项的数学适用范围

下列顺序沿用 R51 的 `#print axioms`。省略共同命名空间 `LeanGeometry.Ilmanen1995`，`S` 指 `ProperImmersedSurfaceSlice`。完整绑定者和定义可用表内模块行号及文末命令定位。文献为 Tom Ilmanen, *Singularities of Mean Curvature Flow of Surfaces*, 1995 Preliminary Version。

### 定理 1，第 20–22 页

流入口 1、2 的材料面带可数相容图册，环境为有限维实内积空间。全域逆图代表 `p 0 0` 已隐含材料非空。时间域含 [0,T)，T > 0。图中联合 C²、空间满秩、速度等于平均曲率、任一前终时闭窗的轨迹适当、可测代表及逐图 Gram 面积均属输入。初始面积界要求所有中心和正半径，常数为 Dπ。第 21 页印刷的 +1 与第 22 页选片窗不符，沿用 −1。

| 编号及名称 | 已证明的条件与结论 |
| --- | --- |
| 1 `IsWeakAreaBlowupAt.exists_radon_weakStaticSurfaceShrinker` | 给定每个负时间都弱收敛的面积吹起 ν，存在 Radon 弱收缩子 W，质量为 ν(−1)，各 ν(t) 为其 √(−t) 面积膨胀。无需亏格界。 |
| 2 `exists_concentrating_slices_with_projection_covers_of_convergent_zoom` | 另需逐片光滑、两倍封帽亏格 ≤ G。对任意给定的趋零正尺度序列及其逐负时间极限，取一个严格递增子列，同时得到 W、τⱼ → −1、两类曲率测度极限、原子界及小曲率投影覆盖。选片另乘 1/√(−τⱼ)。 |
| 14 `exists_quadratic_concentration_of_smooth_low_defect_slices` | 已给联合弱极限 W，各固定球的单位收缩缺陷趋零。光滑切片、亏格界和所有球的 Cr² 增长推出同一子列上两种曲率测度收敛、大原子数界和小球控制。 |
| 15 `exists_weakShrinker_quadratic_concentration_of_smooth_low_defect_slices` | 无需预给 W。在相同缺陷、光滑、亏格及增长条件下同时抽取 Radon 弱收缩子及两类曲率极限。 |
| 16 `HasSelectedGaussProjectionCovers` | 定义有限正交标架族、统一小球与最终每片上的裁剪及分片投影覆盖，允许接缝和多层。 |
| 17 `exists_gauss_patch_projection_covers_on_selected_smallCurvature_slices` | 图中 C³，联合测度及曲率测度已收敛，所有球有 Ωr² 界，x 在质量支撑且 Λ{x} < ε。对 δ > 0、0 < a < b、2√(b² + 2δb) < 1 得 16。 |
| 18 `S.curvatureEnergyMeasure_ball_le_unit_defect_add_quadratic` | 光滑单片、两倍亏格 ≤ G、原点球增长 Cr²。任意 R > 0 的原点开球能量 ≤ 4πG + 96C + 18CR² + 三倍球单位缺陷。 |
| 19 `S.curvatureEnergyMeasure_ball_le_radial_defect_add_quadratic` | 原切片要求所有球增长，对任意中心和正尺度的实际抛物缩放得 18 的估计。 |

这些结论未给出极限整数可整流性、完整的共形分支浸入或删去例外集后的微分同胚。

### 定理 4，第 5–6 页 (7)、(8)、(11)，第 11 页直接证明

令 g 为材料面的两倍封帽亏格取有限值后除以 2，E 为半径 r 的开球中实际 |A|² 的时间积分除以 r²。3、4、8 在闭窗内要求 0 < r、0 ≤ t−r²，同一中心初始面积 ≤ Dπq² 对每个 q > 0 成立，D ≥ 0，且亏格有限。得到时间可积、E ≤ 8πg + CD 和对每个 ε > 0 的 (1−ε)E ≤ 8πg + CD/ε，C = 16π exp(1) + 416π exp(1/4)。

| 编号及名称 | 已证明的条件与结论 |
| --- | --- |
| 3 `integral_curvature_of_smooth_proper_flow` | [0,t] 的开邻域内联合光滑且空间浸入，闭窗内材料速度为 H、整窗到环境的映射适当。材料允许为空。 |
| 4 `integral_curvature_of_compact_flow` | 紧材料面自动给出整窗适当性，保留光滑、浸入、速度、面积与亏格条件。 |
| 5 `isProperMap_closed_flow_window_of_annular_meanCurvature` | t > 0 时，逐片适当并在各时刻、各单位厚度闭环带上局部时间一致地控制 H，从速度方程推出整窗适当性。 |
| 6 `S.annular_curvatureEstimate` | 非空适当浸入单片，图中 C³，平方距离有指定阶 n ≠ 0 的流形光滑性，材料的两倍亏格 ≤ G。单位球 |A|² 积分 ≤ 双倍球 |H|² 积分 + 4πG + 双倍球面积的 24 倍。 |
| 7 `S.annular_curvatureEstimate_radius` | 用位置映射的 n 阶光滑性，任意正 r 上得 6 的缩放版，面积系数为 24/r²。 |
| 8 `exists_integral_curvature_cylinder_of_spacetime_proper_mcf` | 有全域可测代表的图册接口。联合 C²、逐片光滑、满秩、速度、各前缀闭窗轨迹适当，给定初始 Gram 面积。构造同一面积核和真实曲率场并得上述估计。 |
| 9 `smoothFlowArea` | 在给定光滑域内取材料浸入面积，域外延为零。 |
| 10 `smoothFlowArea_spec` | 对域内每时刻证明原生图册上的 Gram 面积公式。 |
| 11 `smoothFlowBallEnergy` | 定义球原像上相对于 9 的材料第二基本形式平方实积分。可积性由流估计另证。 |
| 12 `exists_nativeFlowCharts` | 非空面、开域上光滑浸入及闭窗速度方程推出可数图册、逆图可测代表、联合 C²、满秩和图中速度等式。 |
| 13 `contMDiff_nativeFlowSlice` | 联合光滑限制到域内每个固定时间得空间光滑。 |

仅凭这些历史声明，逐片适当仍不足以直接调用 3，闭时间窗也未包含无需终时切片的版本。

### 定理 2，第 27–28 页

| 编号及名称 | 已证明的条件与结论 |
| --- | --- |
| 20 `sheetSide` | 布尔值真取 A，假取补集。若 A 开，补集包含边界。 |
| 21 `exists_empty_sheetSide_inter_of_disjoint_frontiers` | 预连通 U 中两相边界一连通、一预连通且不交，存在空的选侧交集。 |
| 22 `sheetSide_subset_of_null_inter` | U 开，B 正则开，测度对非空开集为正。选侧交零测推出第一侧内部在 U 中包含于第二侧反侧内部。 |
| 23 `exists_null_sheetSide_inter_of_embedded_disk_limits` | 非平凡滤子上最终有连续单射和两块不交连通材料集，其像恰为两相在 U 内的边界。两相在预连通 U 内按对称差测度趋零，推出某对极限选侧交零测。无需假设圆盘同胚。 |
| 24 `isLocalExtr_of_null_sheetSide_inter` | 非空开集正测、选侧交零测，局部 C¹ 定义函数 φ、ψ，dφ 非零。连续参数 X 局部落在 φ 零集并在 ψ 零点接触，推出 ψ ∘ X 局部极值。 |
| 25 `tangent_eq_of_embedded_disk_limits` | 结合 23、24，另有有限维余维一、dψ 非零、X 可微且导数单射，得 dX 像 = dψ 核。 |
| 26 `surfaceVarifoldFirstVariation_eq_half_drift_of_punctured` | 局部有限 W 在 q 的充分小球有二次质量界，穿孔域中紧支撑 C¹ 测试场满足半漂移第一变分等式，推出整个 U 内等式。 |
| 27 `surfaceVarifoldFirstVariation_eq_half_drift_of_dominated_sheet` | 弱静态收缩子 V 在 q 的小球质量支配 W，配合穿孔等式得同样延拓。支配是输入。 |
| 28 `isWeakStaticSurfaceShrinker_of_punctured` | 全空间去掉一点的测试等式和小球二次质量界推出全空间弱静态收缩子等式。 |

从原文的嵌入流取得所需材料片、相域收敛、支配和穿孔方程，及由弱式获取经典图正则性，均超出此表。R52 的图比较另需经典图输入。

## 复跑和机械检查

使用 Python 3.10 以上版本和含 R51 历史的 Git 仓库。以下命令从含本脚本的仓库根目录开始。`R50`、`R51`、`R52` 分别指向三处独立的历史检出目录，均为绝对路径。R50 先在 C2 复原上文的备份，其余两处按表中 SHA 固定。沿用各自的 `lean-toolchain` 和 `lake-manifest.json`，不要执行 `lake update`。预备依赖和缓存后运行

```sh
set -eu
P="$PWD/scripts/ilmanen_migration/audit.py"
OUT="$(mktemp -d)"
for root in "$R50" "$R51" "$R52"; do
  (
    cd "$root"
    git rev-parse HEAD
    lean --version
    if test -f scripts/check_dependency_lock.py; then
      python3 scripts/check_dependency_lock.py
    fi
    lake build --wfail
    lake test --wfail
    lake test
    lake env lean -DautoImplicit=false -DwarningAsError=true test/LeanGeometryTests/IlmanenFlow.lean
    audit=test/independent/IlmanenFlowAxioms.lean
    if test "$root" = "$R50"; then audit="$R51/$audit"; fi
    lake env lean -DwarningAsError=true "$audit"
    python3 "$P" --extract "$OUT"
  )
done
python3 "$P" "$OUT" > "$OUT/check.tsv"
cmp docs/ilmanen-migration.tsv "$OUT/check.tsv"
sha256sum "$OUT/check.tsv"
```

只有单侧源码时，仍可在该版的构建目录运行 `python3 "$P" --extract "$OUT"`，再运行 `python3 "$P" "$OUT" --check-one 51`，把 51 换成实际轮号。脚本核对源码树、声明集、依赖、位置、类型与定义指纹及总入口可见性。若需查看实际绑定者，在相应检出目录中用只含 `import LeanGeometry`、`set_option pp.explicit true`、`#check @完整名` 和 `#print 完整名` 的 Lean 文件运行 `lake env lean`。表中标为 `module` 的声明请显式导入所在模块。

三版的两种测试和公开调用均通过。R50 在 4.35.0 上使用 R51 的独立公理客户端，R51、R52 在 4.36.0 使用各自版本。表中第三列是单独 `#print axioms` 的数量，第四列为独立客户端审计的项目常量数，计入私有声明。

| 快照 | 严格构建 jobs | 显式检查 | 全量检查（私有） | 模块 |
| --- | ---: | ---: | ---: | ---: |
| R50 | 4781 | 28 | 11562（6310） | 723 |
| R51 | 13146 | 28 | 11526（6278） | 724 |
| R52 | 13166 | 58 | 11658（6366） | 733 |

各版本的 `sheetSide` 无公理依赖，其余显式检查项均只依赖 `propext`、`Classical.choice`、`Quot.sound`，全量传递检查的并集相同。三版的项目常量总数含编译器生成项，不能据计数差推断手写声明有增减。复跑表的 SHA-256 为 `da2b221bc1e7e8015d1d9bdf3ae8406defa4afef8c3b3d7d0518d56d6dce6764`。

### R52 之后的兼容性复查

以下独立于三版清单，只检查当前检出对 R52 既有公开常量的兼容性。在上面已提取 `52.jsonl` 的条件下，从当前仓库根目录执行

```sh
export OUT
ILMANEN_DUMP="$OUT/current.jsonl" lake env lean -DwarningAsError=true scripts/ilmanen_migration/Export.lean
PYTHONPATH=scripts/ilmanen_migration python3 -B - <<'PY'
from pathlib import Path
from audit import Dump
import os

base = Path(os.environ["OUT"])
r52 = Dump(base / "52.jsonl")
now = Dump(base / "current.jsonl")
def exported(d):
    return {name: d.fingerprint(name) for name, decl in d.decls.items()
            if decl.module.startswith("LeanGeometry.Ilmanen1995.") and not decl.private}

old, new = exported(r52), exported(now)
assert len(old) == 5256
assert old.items() <= new.items()
print(len(old), len(new), sorted(new.keys() - old.keys()))
PY
NAMES="$OUT/names52.txt" VISIBLE="$OUT/current.txt" lake env lean -DwarningAsError=true "$OUT/LeanGeometry52.lean"
cmp "$OUT/LeanGeometry52.txt" "$OUT/current.txt"
lake env lean -DautoImplicit=false -DwarningAsError=true "$OUT/root52.lean"
```

这里统计 `LeanGeometry.Ilmanen1995` 所有已导入模块的非私有常量，包括生成项。此口径不同于上面只跟踪 R50 迁移部分的源码声明。最后三行另测 R50 所涉公开名称在 R52 和当前总入口下是否仍然可见、可调用。
