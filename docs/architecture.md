# Library architecture

For work in this checkout use [geometry-research](../.agents/skills/geometry-research/SKILL.md).

LeanGeometry has one main Lake package. It accepts direct contributions
from textbooks and lecture notes alongside results developed in paper
formalizations. Each result has one implementation and can appear under
several subjects and sources in the [knowledge map](knowledge-map.md).

## Where a result belongs

Place a theorem with the mathematical objects needed to state and reuse
it. A proof of a flow estimate may yield a lemma about an arbitrary
immersion. Put that lemma in submanifold geometry and let the flow argument
import it. Review the lemma on its own merits while the paper is still
in progress. Keep technique-specific helpers private.

Preserve the hypotheses that carry mathematical meaning. For example,
weighted transport on a chart works for arbitrary material velocities.
An exact signed Gaussian dissipation formula needs more structure.

| Responsibility | Location and convention |
| --- | --- |
| Upstream APIs | Use standard Mathlib objects first, then compatible pinned upstream APIs, then shared local definitions. Put curated re-exports in [Imports](../LeanGeometry/Imports/). |
| Comparison of mathematical models | Use `LeanGeometry/Compat/` when a conversion is needed. Prove its domain, direction and any equivalence. Reserve [compat/](../compat/) for build compatibility with specific upstream revisions. |
| Shared foundations | Follow Mathlib and Tau Ceti subject names where practical, such as `Geometry/Submanifold`, `Analysis` and `Algebra`. Create directories as results arrive. |
| Established fields | [GMT](../LeanGeometry/GMT.lean) and [MeanCurvatureFlow](../LeanGeometry/MeanCurvatureFlow.lean) have their own top-level entries. Further fields can follow the same pattern as they mature. |
| Independent projects | Separate Lake packages can use the library or pin their own dependencies. Keep the main package independent of them. [Tosatti–KAWA](../papers/Tosatti-KAWA/README.md) and QinBridge are in progress and retain their own builds. |
| Sources and research plans | Keep bibliographic records, corrections and proof status in [paper indexes](../papers/). Link hard-to-find uses in the [knowledge map](knowledge-map.md) and open problems on the [roadmap](../roadmap/README.md). |

### Mathematical generality

Apply the [project rules](../AGENTS.md#mathematical-generality) to the
exact statement a contributor wants to use. Search existing definitions
and results first, then ask three questions.

1. **What stays the same?** Reuse an existing object if its meaning fits.
   If a parameter varies in the source, the proof or a concrete application,
   expose it and check that specializing recovers the original statement
   with the same hypotheses. [Plane multiplicity](../test/LeanGeometryTests/TangentPlane.lean)
   is one example. Keep an extra hypothesis such as integrality on the
   theorems that need it.
2. **What can an example distinguish?** Keep distinct properties separate.
   Prove each implication under its actual hypotheses. A [half-plane at its edge](../test/LeanGeometryTests/TangentConeCompat.lean)
   satisfies the cone criterion and fails the unit blow-up test.
3. **Does the extension require new mathematics?** If that work is
   substantial and the current proof can proceed without it,
   finish the theorem and record the extension on the [roadmap](../roadmap/README.md).
   A future generalization of Brakke flow should recover the [local Brakke results](../papers/GMT-stack/README.md#local-brakke-flow)
   as corollaries.

When unsure, try the source case and a distinguishing example as Lean clients.
A failed specialization is a reason to recheck the assumptions. One
mathematical justification suffices. Neither a second use nor a separate
report for each helper lemma is required.

### When a public name helps

Apply the [LeanAFskills guidance on reusable interfaces](../.agents/skills/lean-project-architecture/SKILL.md)
to the mathematical object. Ask what a caller would lose without the
declaration. A missing theorem, a useful definition or an equivalence
between models can stand on its own, even before a second application.
For a construction extracted from a proof, consider its independent
meaning, likely uses, stability under natural changes of hypotheses and
the work it saves. Weigh the relevant considerations case by case.

Compare the best existing call with the proposed one at the intended
type. If only the name or a parameter value would change, call the existing
theorem directly. If finding it is the difficulty,
[index a working example](knowledge-map.md#varifold-restriction).
A short lemma can earn its name by discharging mathematical assumptions
or connecting two models. When the upstream formulation repeatedly gets
in the way of a geometric argument, test a rule in the language of the
subject that lets callers work without unfolding the representation.
Prefer one natural result from which clients can recover the desired
consequences under their original assumptions. For example, equality of
measures supports evaluation, integration and almost-everywhere reasoning.
Try rewriting with it before naming separate corollaries.

If a step repeats, try composing existing results before extracting it.
Use a local `have` within a proof or a private helper for nearby proofs.
Revisit a public interface when independent callers repeatedly need the
same conversion. Check that they use the same objects and assumptions
and that the interface actually removes the work. See the
[worked comparisons](../roadmap/mathematical-review.md#p2511--what-earns-a-public-name).

When upstream later covers an existing result, first check the old uses
against the new statement, including implicit assumptions and rewrite
direction. Where possible, reuse upstream in the proof and keep the
published import, name and type working. Consider migrating callers
separately if the upstream interface serves them equally well. Retain
a useful geometric interface even if its proof becomes a single call.

## Naming

Apply these conventions to new work and to the subject modules introduced
during extraction. Keep existing import paths and fully qualified names
usable. Leave unrelated historical names in place.

The examples below illustrate naming in a first variation API.

| Choice | How to decide | Example |
| --- | --- | --- |
| File path | Choose the mathematical object and one focused topic. | `LeanGeometry/GMT/Varifold/FirstVariation.lean` |
| Lean module | The path from the source root determines the dotted import. Minimize the dependencies a client needs. | `LeanGeometry.GMT.Varifold.FirstVariation` |
| Namespace | Choose where a user of the object would look for a result. Keep related operations together across files. | `LeanGeometry.GMT.Varifold` |
| Declaration | State the conclusion, adding distinguishing hypotheses in order with `_of_`. | `firstVariation_add` |
| Source index | Link each edition, tag or theorem number to the same fully qualified declaration and record its scope. | Simon, Allard, Ilmanen and GMT-stack can share an entry in the [knowledge map](knowledge-map.md). |

1. Search neighboring modules and pinned upstream APIs before introducing
   a name. Use UpperCamelCase for directories and Lean files. A parent
   directory supplies context, as in `QValued/Dirichlet/Compactness.lean`.
   Reserve `Basic.lean` for definitions and their immediate properties.
2. Use recognized mathematical names such as Allard, Huisken, Brakke
   and Sobolev. Prefer `Rectifiable/TangentPlane.lean` or
   `MeanCurvatureFlow/Smooth/Transport.lean` to author codes, lemma
   numbers or workflow labels such as `Aux`, `Part1`, `Step2`, `New` and `Final`.
3. Follow [Mathlib naming conventions](https://leanprover-community.github.io/contribute/naming.html).
   Use UpperCamelCase for types, structures, classes and predicates such
   as `IsStationary`, lowerCamelCase for data and operations such as
   `firstVariation`, and snake_case for proofs, preserving the spelling
   of embedded operations and lowercasing the initial of embedded type
   names, as in `isCompact_preimage`. Use an object's namespace when that
   enables natural dot notation. An extraction can retain the original
   namespace even when the module path changes.
4. Check the proposed import and name in a small client. When moving an
   API, test the old path independently so that another import cannot
   mask a missing re-export. Fix affected index links.

The [import check](#import-checks-and-verification) requires each module
path component to start with an uppercase letter and contain only letters
and digits. It flags possible proof-stage suffixes for review.

## Public imports and compatibility

Use `module` for library files and the `LeanGeometry` namespace for local geometry.
`import LeanGeometry` preserves the existing broad API. A subject import
such as `LeanGeometry.GMT` or a more focused client can avoid loading
unrelated theories. Reserve `public import` for modules needed by the
public API. Use ordinary `import` for proof dependencies. Both count
toward the build graph. Use the [starter](../examples/starter/README.md)
to try a single module.

The root and subject entries preserve existing imports. For newer
topics, import the module listed in the
[knowledge map](knowledge-map.md#topic-and-source-index) directly. In
particular, `MeanCurvatureFlow` covers smooth flows, and `GMT.Varifold`
still covers the historical surface model. Import the general interfaces
below for other dimensions or weak flows.

| Import below `LeanGeometry` | Use it for |
| --- | --- |
| [GMT.Varifold.Surface](../LeanGeometry/GMT/Varifold/Surface.lean) | The two-plane model and the mass of a material pushforward |
| [GMT.Varifold](../LeanGeometry/GMT/Varifold.lean) | Integrality for proper immersed surfaces |
| [GMT.Rectifiable.Density](../LeanGeometry/GMT/Rectifiable/Density.lean) | Density from a unit tangent blow-up |
| [GMT.Varifold.Integral](../LeanGeometry/GMT/Varifold/Integral.lean) | Rectifiable and integral varifolds on open sets |
| [GMT.Varifold.FirstVariation](../LeanGeometry/GMT/Varifold/FirstVariation.lean) | First variation, stationarity and curvature |
| [MeanCurvatureFlow.Brakke](../LeanGeometry/MeanCurvatureFlow/Brakke.lean) | Local integral Brakke flows and mass drops |
| [Compat.Varifold.FirstVariation.Basic](../LeanGeometry/Compat/Varifold/FirstVariation/Basic.lean) | First variation in PaperLib's projection model |
| [Compat.Varifold.Stationary](../LeanGeometry/Compat/Varifold/Stationary.lean) | Stationary density and mass ratios without Brakke flow |
| [Compat.Brakke.PaperLib](../LeanGeometry/Compat/Brakke/PaperLib.lean) | Whole-space comparison with PaperLib |
| [Geometry.Submanifold.Variation](../LeanGeometry/Geometry/Submanifold/Variation.lean) | Cutoff first variation and weighted transport for material fields |
| [Geometry.Submanifold.CurvatureEstimate](../LeanGeometry/Geometry/Submanifold/CurvatureEstimate.lean) | The corrected local estimate for a proper immersion into an open ball |
| [MeanCurvatureFlow.Basic](../LeanGeometry/MeanCurvatureFlow/Basic.lean) | The normal-velocity equation with arbitrary tangential velocity |
| [MeanCurvatureFlow.Material](../LeanGeometry/MeanCurvatureFlow/Material.lean) | Smooth charts and induced area for that equation |
| [MeanCurvatureFlow.Brakke.Shrinker](../LeanGeometry/MeanCurvatureFlow/Brakke/Shrinker.lean) | Brakke equality for the specified shrinker evolution |
| [MeanCurvatureFlow.TangentFlow.UnitComponents](../LeanGeometry/MeanCurvatureFlow/TangentFlow/UnitComponents.lean) | Intermediate sheet limits in the Ilmanen development |

For [Q-valued functions](../LeanGeometry/GMT/QValued.lean), append
`Matching`, `Lipschitz`, `Sobolev`, `Trace`, `Dirichlet`, `Compactness`,
`Frequency`, `Regularity` or `SingularSet` to `LeanGeometry.GMT.QValued`.
The [Dirichlet client](../test/LeanGeometryTests/QValuedDirichletOnly.lean)
uses Theorem 0.8 with a normed target and no other geometry import.

The [Ilmanen compatibility entry](../LeanGeometry/Ilmanen1995.lean)
preserves access to earlier results, including progress toward open goals.
Checked modules under historical author names belong to the main package.
They can supply prerequisites if the dependency graph stays acyclic.
For example, `MeanCurvatureFlow.Basic` still uses the curvature vector from
[VectorFirstVariation](../LeanGeometry/Ilmanen1995/VectorFirstVariation.lean).
The signed and general flows now share a [material cover](../LeanGeometry/Geometry/Submanifold/MaterialCover.lean).
The [migration plan](../roadmap/README.md#gradual-ilmanen-migration) keeps
old names usable as more definitions move to subject modules.

PaperLib remains an explicit opt-in import. The [integration test](../test/LeanGeometryTests/PaperLibSmoke.lean)
checks seven pinned modules alongside the root. See [PaperLib integration](paperlib-integration.md)
for the scope of the joint checks. Keep Lean and Tau Ceti at 4.36 through
the refactor. Revisit [upgrades](../roadmap/agent-workflow.md#when-a-newer-dependency-might-help)
afterwards with an interface comparison and a fresh audit.

For planned work in GMT and mean curvature flow, consult the
[mathematical roadmap](../roadmap/gmt-and-mcf.md) before choosing carriers
or importing a proof from another library.

## Import checks and verification

When changing main-library imports, paths or test registration, run
`python3 scripts/check_imports.py` from the root. It uses the native
`lean --deps-json --stdin` parser to check missing modules,
cycles, package boundaries and test registration. To find candidate clients
without building, pass one or more modules, for example

```sh
python3 scripts/check_imports.py LeanGeometry.GMT.Varifold.Basic LeanGeometry.GMT.Varifold.Integral
```

For the forward graph use `lake --json --no-build query +LeanGeometry.GMT.Varifold.Basic:transImports`.
For pruning, try `lake shake --keep-public --explain MODULE` on current builds.
Recheck proposed removals after splitting imports. The [stationary density proof](../LeanGeometry/Compat/Varifold/Stationary.lean)
uses `VarifoldMonotonicity` directly. The original [FirstVariation](../LeanGeometry/Compat/Varifold/FirstVariation.lean)
and [Density](../LeanGeometry/Compat/Varifold/Density.lean) imports still expose
`toPaperLib_curvature` and its Brakke dependency.

The project query groups concrete [Lake test targets](agent-feedback.md#choosing-a-check)
across inputs and follows static imports into `test/independent/*.lean`,
[Starter](../examples/starter/README.md) and the [knowledge map](knowledge-map.md).
After building the relevant imports, pass selected indexed module names to
`lake env python3 scripts/check_knowledge_map.py` for isolated visibility checks.
Omit names to check the entire index. Static reachability alone cannot show
which results a proof uses or cover dynamic audits and separate package builds.

The [issuer](acceptance.md#issue-the-result-automatically) runs the full
main-library checks on the clean revision. See [CI](../.github/workflows/lean.yml)
for the independent build and client commands.

The Lake glob covers the main source tree. The [whole-library audit](../test/independent/LibraryAxioms.lean)
enumerates the root and all source modules independently, including
private declarations and modules outside the public import graph. It
checks the transitive dependencies of each local declaration against
`propext`, `Classical.choice` and `Quot.sound`. Rebuild before running
it so the object files reflect the sources. The separate Ilmanen and
Q-valued checks retain named results and subject-level diagnostics.

[DLSIntrinsic](../test/independent/DLSIntrinsic.lean) separately checks
whether intrinsic proofs depend on extrinsic constructions.

To inspect one theorem through its own import, use a focused probe.

```sh
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import LeanGeometry.MeanCurvatureFlow.Brakke
#print axioms LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn.drop
LEAN
```

## Existing interfaces and pinned dependencies

### MCF 的公共入口与依赖

- [`LeanGeometry.MeanCurvatureFlow`](../LeanGeometry/MeanCurvatureFlow.lean) 汇总 `Monotonicity` 与 `Density`；下游可只导入其所需入口，不必导入整库。
- [`Monotonicity`](../LeanGeometry/MeanCurvatureFlow/Monotonicity.lean) 提供原有符号流的中心平移、精确单调及重标度恒等式，并公开一般向量流的导数非正性。两种流的几何假设不同，不假定它们的接口等价。
- [`Density`](../LeanGeometry/MeanCurvatureFlow/Density.lean) 直接重导出半开域的 `InitialGaussianDensity`；该导入链已包含旧有符号流与一般向量流的密度声明，不重复定义。
- [`Gaussian`](../LeanGeometry/MeanCurvatureFlow/Gaussian.lean) 是仅依赖 Mathlib 的公共叶模块，保留热核定义和演算。旧 `LeanGeometry.Huisken1990.Gaussian` 是转发入口，完全限定名不变；其他 Huisken/Ilmanen 路径保持原样。

当前不拆 `ClassicalFlow → AtlasFlow → Monotonicity` 的历史内部依赖；一般向量流沿用 Ilmanen 模块中的向量第一变分。这些是现存的实现依赖，不是新的两套几何定义。旧导入和新入口分别由单独的模块客户端测试，避免根入口掩盖不完整的重导出。

来源追溯：[Huisken (1990)](../papers/Huisken1990/README.md) · [GMT-stack 14.4.4](../papers/GMT-stack/README.md)。

### Q 值函数的公共入口与依赖

[`LeanGeometry.GMT.QValued`](../LeanGeometry/GMT/QValued.lean) 汇总 `LeanGeometry.QValued` 命名空间中的声明。单独使用[匹配距离](../LeanGeometry/GMT/QValued/Matching.lean)或[内蕴 Sobolev 定义](../LeanGeometry/GMT/QValued/Sobolev.lean)时可直接导入对应叶模块。需要在 `Sym E Q` 上使用匹配度量时，在本地启用 `attribute [local instance] LeanGeometry.QValued.matchingMetric`。

- **边界迹。** 在有界 Lipschitz 开集上，实值 W¹,² 函数具有[标量平均迹](../LeanGeometry/GMT/QValued/DLSSobolevTrace.lean#L68-L76)，零迹函数可由[紧支光滑函数逼近](../LeanGeometry/GMT/QValued/DLSSobolevTrace.lean#L54-L64)。[定理 0.8](../LeanGeometry/GMT/QValued/DLSTheorem08.lean#L88-L97)通过 [`sameTrace_iff`](../LeanGeometry/GMT/QValued/DLSTheorem08.lean#L42-L46) 把变分迹比较转为边界迹比较。重建边界映射时，[`dls_boundary_reconstruction`](../LeanGeometry/GMT/QValued/DLSBoundaryReconstruction.lean#L99) 保留原 L² 参数顺序，一般 Lᵖ 版本使用 [`dls_boundary_reconstruction_all`](../LeanGeometry/GMT/QValued/DLSBoundaryReconstruction.lean#L69)。
- **从正则性到奇异集。** [统一能量比较](../LeanGeometry/GMT/QValued/DLSUniformComparison.lean)给出局部 Hölder 代表。[奇异集维数估计](../LeanGeometry/GMT/QValued/DLSSingularInduction.lean)用满重集估计和局部分裂对 Q 归纳。[平面孤立性](../LeanGeometry/GMT/QValued/DLSIsolatedCentered.lean)另用齐次分类与切映射唯一性。

[综合调用](../test/LeanGeometryTests/QValuedIntegration.lean)随常规测试运行。独立检查分为三项。[DLSMain](../test/independent/DLSMain.lean) 从根入口按预期类型调用引言的五项结果，[QValuedAxioms](../test/independent/QValuedAxioms.lean) 遍历 Q 值模块的公开和私有声明，[DLSIntrinsic](../test/independent/DLSIntrinsic.lean) 追踪第 4 章和勘误所选证明的依赖，以定理 2.4 检验能否识别嵌入的使用。

## 版本选择与接入范围

项目使用 [Lean 4.36.0](../lean-toolchain)。[根锁](../lake-manifest.json) 共 18 项，含 16 个 Git 包和 2 个仓内相对路径包。Mathlib 固定在 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。[Lake 配置](../lakefile.toml) 直接固定 Qin，统一解析 OpenGA 与 QinCompat 所需的版本。PaperLib 接入时新增 `FormalPapers` 及其传递依赖 `cslib`、`«cslib-frontier»`。迁移前的 Lean 4.35.0 与 Mathlib `56a00585` 基线、依赖变更和回归检查见[迁移记录](toolchain-migration-v4.36.0.md)。

| 官方库与选定 revision | 上游环境与本项目实际选择 |
| --- | --- |
| Qin `13c41a632efb8fbf93101c8a20f2a9214ab33240` | 上游使用 Lean 4.35.0-rc3。QinCompat 提供度量、Euler 特征与简单多边形三角剖分所需模块。平凡联络的通用光滑性证明由本库从 Qin 适配。[原版实验与适配范围](qin-integration.md) |
| OpenGA `91145620382c5e7d138ebaa77f921b316161b95d` | 上游使用 Lean 4.33.1。OpenGACompat 从固定提交提取参数化 varifold 及其 6 个依赖文件，调整模块头、导入路径与可见性，并将证明中的 `Measure.add_apply` 换为 `add_apply`。保留数学声明与 Apache-2.0 署名。[补丁](../compat/openga/openga-9114562-module.patch) · [构建规则](../compat/openga/lakefile.lean) |
| TauCeti `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` | 官方标签 `v4.36.0` 与根项目使用相同的 Lean 及 Mathlib。直接导入诱导度量、`FirstVariation.Basic` 的曲线能量第一变分和平凡丛联络。根入口未引入 TauCeti 的外在平均曲率或 varifold 第一变分。[上游版本记录](upstreams.json) |
| EllipticRegularityLean `1e29da02bcc6e3c2359a5b8e0559e76d02ec4002` | 原 Lean 4.35.0-rc2、Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`。直接使用两项未经修改的原版证明：Brunn–Minkowski 定理，以及高斯 Poincaré 命题 1.21 的完整提供者。Scott 的 A-free-measures 另行登记于候选索引。[上游声明及文献](knowledge-map.md) |
| FormalPapers `91adefe6461210c45db016e24d90cbff62062886` | 与根项目共用 Lean 4.36.0、Mathlib 和 TauCeti。测试直接使用 PaperLib 的投影 Grassmannian、varifold、Brakke 流、光滑平均曲率流、子流形第一变分、单调性与第二基本形式模块。[接入边界与公理审计](paperlib-integration.md) |

Scott 的高斯 Poincaré 公共入口直接导入 `PDEFoundation.Analysis.Inequalities.GaussianPoincare.Final`，保留原名 `PDE.GaussianPoincare.gaussian_poincare_full`。[高斯估计及数学前提](knowledge-map.md) · [CI](../.github/workflows/lean.yml)

**历史兼容性实验（Lean 4.35.0）。** 当时使用 TauCeti `v4.35.0+patch1`（`040e460d`）。另测 `main-2026-12-02` 时，`TauCeti.Algebra.Star.PartialIsometry` 缺少 `Mathlib.Algebra.Order.Star.Projection`。OpenGA 的原版参数化模块可以编译，但无法直接被 `module` 文件导入。Scott 的 `Ch1Statements.GaussianPoincare` 和 Almgren 频率入口分别在 `EuclideanBall/Topology.lean:26` 和 `Cutoff/Profile.lean:179` 失败。这些实验仅说明当时的选型依据，详见[上游索引](upstreams.json)。

### First variation on newer dependencies

[First variation](../roadmap/gmt-and-mcf.md#first-variation) is a reason to
[test a future upgrade](../roadmap/agent-workflow.md#when-a-newer-dependency-might-help).
Keep the current pins. The varifold decomposition below was compared from source.

- [Tau Ceti v4.37.0](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Geometry/MeasureTheory/Varifold/FirstVariation/MeanCurvature.lean#L221-L231) has the decomposition.
  The [matching PaperLib version](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/lake-manifest.json)
  lacks paths used by the [joint client](../test/LeanGeometryTests/PaperLibSmoke.lean#L5-L11)
  for Brakke flow, smooth MCF and submanifold variation. The paths were
  [already absent](https://github.com/google-deepmind/formal-papers/tree/a3e4347d2b7bb56d2ce731b661b1faa28e080304/PaperLib/Geometry) before 4.37.
  Check the [Brakke comparison](../LeanGeometry/Compat/Varifold/FirstVariation.lean#L4)
  and the [package rename](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/lakefile.toml#L1) to `PaperLib`
  with the [repository-based lookup](../scripts/prepare_paperlib_checkout.py).
  See the [three original calls and recovery limits](paperlib-integration.md#上游缩减公开范围时).
- For [trace charts](../LeanGeometry/GMT/QValued/DLSTraceChart.lean), the isolated
  4.37 trial built [QValuedTrace](../test/LeanGeometryTests/QValuedTrace.lean)
  and its 74 main modules using [GraphFlattening.Basic](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Analysis/Calculus/GraphFlattening/Basic.lean).
  Use the new continuous linear maps [`W1p.value` and `W1p.gradient`](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Analysis/Sobolev/W1p/Basic.lean#L406-L412).
  Keep `W1p0.valueL` for the zero boundary space. Recheck both directions
  of `pull_mem_iff`, the strict inequality in `mem_ofGraph_domain` and all
  the client's axiom checks when carrying these edits to a new version.
- [Copying the theorem alone](https://github.com/TauCetiProject/TauCeti/blob/29f3df25f8ea30b06c34d3f8eeb97136f1b83b55/TauCeti/Geometry/MeasureTheory/Varifold/FirstVariation/MeanCurvature.lean#L1-L18) misses
  `FirstVariation.Measure`, `Bochner.WithDensity` and `Decomposition.RNDeriv`.
  The import difference spans 15 modules (4,735 lines). A minimal port
  may need less. If needed earlier, test the [vector argument](https://github.com/TauCetiProject/TauCeti/blob/46fa192d0b4b90fff4019e1acb9c7e739fa4e64c/TauCeti/Analysis/Distribution/Mass/Polar/Vector.lean#L91-L227)
  with the [pinned polar density](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Distribution/Mass/PolarDensity.lean#L211-L271). Preserve
  [Apache 2.0](https://github.com/TauCetiProject/TauCeti/blob/29f3df25f8ea30b06c34d3f8eeb97136f1b83b55/LICENSE#L89-L128), notices, revision and
  source paths, mark changes and replace the port once the upstream passes
  the same clients.

## Qin 的构建与导入边界

Lake 从官方仓库获取固定提交。`prepareQin` 调用[生成器](../compat/qin/prepare.py) 校验 HEAD，用 `git cat-file` 读取度量叶模块及 Euler 特征、三角剖分所需的传递依赖，再应用三份补丁。[构建规则](../compat/qin/lakefile.lean) 将结果写入 `compat/qin/.lake/build/qin-src/`。三个入口分别为 `QinCompat.Geometry.Metric.Basic`、`QinCompat.Topology.SimplicialComplex.GeometricEulerCharacteristic` 和 `QinCompat.External.ClassificationOfSurfaces.PrePolygonTriangulation`。[版本和实验记录](qin-integration.md)

[Riemannian](../LeanGeometry/Imports/Riemannian.lean) 公开导入度量模块。Ilmanen 证明也用到 Qin 的拓扑结果。[MaterialSimplicialEuler](../LeanGeometry/Ilmanen1995/MaterialSimplicialEuler.lean) 用普通 `import` 引入 Euler 特征，[InscribedPolygonInsideComplex](../LeanGeometry/Ilmanen1995/InscribedPolygonInsideComplex.lean) 用 `public import` 引入三角剖分。

此前 `QinCompat.Geometry.Connection.Trivial` 与 PaperLib 间接导入的 TauCeti 模块都会声明同名平凡联络。接入 PaperLib 后，生成器停用旧联络模块。`CovariantDerivative.trivial` 与 `CovariantDerivative.trivial_apply` 统一由 TauCeti 提供。原调用 `CovariantDerivative.trivial I M F` 现写为 `CovariantDerivative.trivial (I := I) (M := M) F`。

TauCeti 为实数域上的 `C²` 流形提供光滑性实例。[Bundles](../LeanGeometry/Imports/Bundles.lean) 从 Qin 适配的 `CovariantDerivative.trivial_contMDiff` 则适用于任意非平凡赋范域、`[IsManifold I 1 M]` 和任意阶 `n : ℕ∞ω`。该实例以优先级 900 补充上游实例，证明使用 `contMDiffAt_section_iff`。[下游用例](../test/LeanGeometryTests.lean) 分别检查联络求值和一般情形的实例推断。

普通 Lean 文件还会载入间接依赖中的私有声明。[标准单纯形的两个 Qin 实例](qin-integration.md)使用独立名称，与 TauCeti 一同载入时优先采用上游的实例。后续引入其他 Qin 模块时，仍须检查其传递依赖，避免把旧联络或另一份度量实现重新带入。Qin 全库及深层 Levi-Civita、曲率或特征类结果仍需各自的端点验证。
