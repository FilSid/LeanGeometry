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
| Comparison of mathematical models | Use [Bridges](#mathematical-comparisons) when a conversion is needed. Prove its domain, direction and any equivalence. See [external/](../external/) for pinned sources and the [retirement manifest](package-retirements.json) for the former build adapters. |
| Shared foundations | Follow Mathlib and Tau Ceti subject names where practical, such as `Geometry/Submanifold`, `Analysis` and `Algebra`. Create directories as results arrive. |
| Established fields | [GMT](../LeanGeometry/GMT.lean) and [MeanCurvatureFlow](../LeanGeometry/MeanCurvatureFlow.lean) have their own top-level entries. Further fields can follow the same pattern as they mature. |
| Independent projects | Separate Lake packages can use the library or pin their own dependencies. Keep the main package independent of them. The [Tosatti index](../papers/Tosatti-KAWA/README.md) now points to [subject modules](kawa-imports.md) built under the root lock. |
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

The root includes the local density, varifold and Brakke interfaces.
`MeanCurvatureFlow` collects smooth flows. Use `MeanCurvatureFlow.Brakke`
for weak flows. [GMT.Varifold](../LeanGeometry/GMT/Varifold.lean) combines
general dimensions and the historical projection model. Its theorem for
proper immersions still loads the paper development. For general dimensions
alone, `Integral` and `FirstVariation` both export `Basic`.
[Examples and comparisons](knowledge-map.md#topic-and-source-index) have
their own imports.

| Import below `LeanGeometry` | Use it for |
| --- | --- |
| [GMT.Varifold.Surface](../LeanGeometry/GMT/Varifold/Surface.lean) | The two-plane model and the mass of a material pushforward |
| [GMT.Varifold](../LeanGeometry/GMT/Varifold.lean) | Weight, integrality and first variation in general dimension, plus integrality for proper immersed surfaces |
| [GMT.Varifold.SurfaceVariation](../LeanGeometry/GMT/Varifold/SurfaceVariation.lean) | First variation and stationarity in the projection model |
| [GMT.Varifold.IntegralSurface](../LeanGeometry/GMT/Varifold/IntegralSurface.lean) | The surface integrality predicate independent of the immersion theorem |
| [GMT.Rectifiable.SurfacePatches](../LeanGeometry/GMT/Rectifiable/SurfacePatches.lean) | Lipschitz covers from strong tangent two-planes |
| [GMT.Rectifiable.Density](../LeanGeometry/GMT/Rectifiable/Density.lean) | Density from a unit tangent blow-up |
| [GMT.Varifold.Integral](../LeanGeometry/GMT/Varifold/Integral.lean) | Rectifiable and integral varifolds on open sets |
| [GMT.Varifold.FirstVariation](../LeanGeometry/GMT/Varifold/FirstVariation.lean) | First variation, stationarity and curvature |
| [MeanCurvatureFlow.Brakke](../LeanGeometry/MeanCurvatureFlow/Brakke.lean) | Local integral Brakke flows and mass drops |
| [Bridges.Varifold.FirstVariation.Basic](../LeanGeometry/Bridges/Varifold/FirstVariation/Basic.lean) | First variation in PaperLib's projection model |
| [GMT.Varifold.Stationary](../LeanGeometry/GMT/Varifold/Stationary.lean) | Stationary density and mass ratios without Brakke flow |
| [Bridges.Brakke.PaperLib](../LeanGeometry/Bridges/Brakke/PaperLib.lean) | Whole-space comparison with PaperLib |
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
The [migration table](../papers/Ilmanen1995/README.md#shared-foundations)
links the original imports to their implementations. The smooth flow
equation imports only [chart mean curvature](../LeanGeometry/Geometry/Submanifold/MeanCurvature.lean)
from this library. The signed and general flows share a
[material cover](../LeanGeometry/Geometry/Submanifold/MaterialCover.lean).

Some narrow imports shed incidental exports. If a client used
`MeanCurvatureFlow.Basic` for chart variation, add
`Geometry.Submanifold.Variation.Chart`. For the two MCF area corollaries
add `MeanCurvatureFlow.ChartArea` when using `Basic`,
`Geometry.Submanifold.Variation` or their narrow callers. This includes
`GMT.MeanCurvatureFlow.ChartCurvature`, `ChartIntegrandContinuity` and
`GaussianDissipationContinuity`. To recover the surface Gauss equation
also import `Ilmanen1995.MaterialSecondFundamental`. Its import alone
does not supply the two flow corollaries. For the proper-immersion
theorem formerly visible through `Compat.Rectifiable.Surface`, import
`Ilmanen1995.IntegralSurfaceVarifold` or the broader
`GMT.Varifold`. Import upstream calculus rules [directly](../test/LeanGeometryTests/GaussianChartRegularity.lean)
when needed.

PaperLib remains an explicit opt-in import. The [integration test](../test/LeanGeometryTests/PaperLibSmoke.lean)
checks seven pinned modules alongside the root. See [PaperLib integration](paperlib-integration.md)
for the scope of the joint checks. Keep Lean and Tau Ceti at 4.36 through
the refactor. Revisit [upgrades](../roadmap/agent-workflow.md#when-a-newer-dependency-might-help)
afterwards with an interface comparison and a fresh audit.

For planned work in GMT and mean curvature flow, consult the
[mathematical roadmap](../roadmap/gmt-and-mcf.md) before choosing carriers
or importing a proof from another library.

### Downstream compatibility

Protect the documented imports, named mathematical results, their
hypotheses, conclusions, instances and behavior needed by real callers.
Test through the advertised import. Preserve necessary re-exports
or supply a reviewed migration path. A private definition can still
affect public behavior and every local body remains in the axiom audit.

The exact inventory, generated names and proof edges record a particular
migration. Clients should use the [subject imports](kawa-imports.md)
rather than building new proofs on generated helpers. Keep the opt-in
`LegacyLecture` and `LegacyIntegration` imports through this transition.
Before dropping a compatibility entry, identify remaining consumers,
migrate or replace their calls, check the affected public imports and
document the replacement. Preserve the dated comparisons with the
retirement revision. Use [full snapshots](public-interface.md) when
the change can affect many entry points.

Choose a [pinned revision](../examples/starter/README.md#use-a-pinned-git-revision-in-a-separate-project)
and the narrowest documented public import that provides the result.
Check the resolved commits in your own manifest, especially if you
already use Mathlib, Tau Ceti or PaperLib. A direct requirement can
override a transitive one. The same Lean version alone does not preserve
[upstream import paths](paperlib-integration.md#when-public-modules-disappear).

Prefer named public results and their evaluation theorems over incidental
imports, generated names and unfolding implementation details. A public
import can remain stable even when a proof moves. When moving a module or
renaming a result, retain a forwarding import or compatible name where
practical and test the old and new clients separately. If meanings change,
explain the former and new hypotheses, conventions and available conversions
in the subject or paper index. Record breaking changes and replacement
calls in the [migration notes](toolchain-migration-v4.36.0.md) for an
upgrade or the [research history](research-progress.md) for a local change.
A shared name alone cannot certify equivalence.

### Mathematical comparisons

Choose the import for the mathematical operation. For a new comparison
use `LeanGeometry.Bridges` and the relevant subject. Keep independent
mathematics under its own subject even when the proof uses a comparison.
The [PDE comparison](elliptic-integration.md) and
[surface variation test](../test/LeanGeometryTests/SurfaceProjection.lean)
show why the two sides of a conversion can require different assumptions.

The table covers all 19 former `LeanGeometry.Compat` entries. Brace lists
denote separate files. Prefix new entries with `LeanGeometry.` too.

| Former suffix | Current imports | Direction and limits |
| --- | --- | --- |
| Grassmannian.{PaperLib,Surface} | Bridges.Grassmannian.{PaperLib,Surface} | In finite-dimensional real inner product spaces use the orthogonal projection in either direction. Surface planes have rank two. The inverse takes the range. |
| Rectifiable.Cone | Bridges.Rectifiable.Cone | A unit blow-up gives the prescribed cone test in positive dimension. The converse fails at a half-plane edge. |
| Rectifiable.Surface | Bridges.Rectifiable.Surface | The two countable Lipschitz covers agree on arbitrary subsets of a Borel normed group. The coordinate change and its inverse are Lipschitz. No isometry is required. |
| Varifold.Basic | Bridges.Varifold.Basic | Push the joint measure forward by position and projection. This preserves spatial weight. Weight alone cannot recover the plane. |
| Varifold.{FirstVariation.Basic,FirstVariation} | Bridges.Varifold.{FirstVariation.Basic,FirstVariation} | The measurable embedding preserves first variation. Measurable opens suffice to transfer orthogonal mean curvature to PaperLib. Reversing a pushforward requires a measure supported on its image. |
| Varifold.Integral | Bridges.Varifold.Integral | Transfer carrier and positive integer multiplicity from unit tangents in positive dimension. The cone criterion alone does not give the reverse implication. |
| Varifold.{Stationary,Density} | Bridges.Varifold.{Stationary,Density}, GMT.Varifold.Stationary | Stationarity is equivalent for the mapped measure when opens are measurable. The density theorems assume a Borel space and interior control. The aggregate Density import also exposes curvature. |
| Varifold.Plane | GMT.Varifold.{Plane,StationaryPlane}, Bridges.Varifold.{Plane,Density} | The area measure lifts to a plane of unit multiplicity and maps to the corresponding flat model. The old aggregate also exposes Density. |
| Brakke.PaperLib | Bridges.Brakke.PaperLib, MeanCurvatureFlow.Brakke.WholeSpace | A local integral flow on the whole space satisfies the PaperLib integral Brakke inequality for nonnegative compactly supported C¹ tests. Every global test restricts to an admissible slab test. Crossing a spatial boundary can introduce a singular term. The reverse flow implication is not asserted. |
| Immersion.MeanCurvature | Bridges.Immersion.MeanCurvature | For the same metric and diagonal terms multiply the average by the source dimension to get the trace. Divide in positive dimension. Both are zero for an empty frame. |
| PDE.{Coordinates,PrekopaLeindler,BrunnMinkowski,GaussianPoincare} | Analysis.PDE.{Coordinates,PrekopaLeindler,BrunnMinkowski,GaussianPoincare} | Native product coordinates and proofs. The heat kernel dilation requires positive time. Keep the two original [elliptic endpoints](elliptic-integration.md) and their dimension assumptions. |
| PDE.{Euclidean,Gradient} | Analysis.PDE.{Euclidean,Gradient}, Bridges.PDE.{Euclidean,Gradient} | Recover the linear functional from its coordinate values. Compare product norm and Euclidean length with factors 1 and √d. They need not be equal. |

The old Gradient entry also exposes four existing estimates through
`Bridges.PDE.Gradient`. They bound basis vectors, coordinate derivatives
and lengths in the same coordinates as the comparison. Their names in
`PDE.GaussianPoincare` are `norm_basisVec_le`, `abs_classicalGradient_le`,
`bound_vecNormSq_gradient` and `norm_le_one_add_vecNormSq`.
The root still keeps PaperLib opt-in.

The existing geometry names under `LeanGeometry.Compat` and the
elliptic names under `PDE` remain valid. Changing these names would
break qualified calls, open namespaces and existing proof references.
The old files contain forwarding imports for downstream users. No
implementation imports them. Before removing any forward, identify
the migrated clients, repeat the public export comparison and test the
replacement without any old import. Retain it while support for
existing imports is promised. These Lean modules have no connection
to the [retired Lake packages](package-retirement.md).

## Import checks and verification

When changing main-library imports, paths or test registration, run
`python3 scripts/check_imports.py` from the root. It uses the native
`lean --deps-json --stdin` parser to check missing modules,
cycles, package boundaries and test registration. It also checks that
the root avoids PaperLib imports and the extracted subjects stay independent
of the Ilmanen modules, including proof dependencies. To find candidate clients
without building, pass one or more modules, for example

```sh
python3 scripts/check_imports.py LeanGeometry.GMT.Varifold.Basic LeanGeometry.GMT.Varifold.Integral
```

For the forward graph use `lake --json --no-build query +LeanGeometry.GMT.Varifold.Basic:transImports`.
For pruning, try `lake shake --keep-public --explain MODULE` on current builds.
Recheck proposed removals after splitting imports. The [stationary density proof](../LeanGeometry/GMT/Varifold/Stationary.lean)
uses `VarifoldMonotonicity` directly. The [FirstVariation](../LeanGeometry/Bridges/Varifold/FirstVariation.lean)
and [Density](../LeanGeometry/Bridges/Varifold/Density.lean) imports still expose
`toPaperLib_curvature` and its Brakke dependency.

The project query groups concrete [Lake test targets](agent-feedback.md#choosing-a-check)
across inputs and follows static imports into `test/independent/*.lean`,
[Starter](../examples/starter/README.md) and the [knowledge map](knowledge-map.md).
After building the relevant imports, pass selected indexed module names to
`lake env python3 scripts/check_knowledge_map.py` for isolated visibility checks.
Omit names to check the entire index. Static reachability alone cannot show
which results a proof uses or cover dynamic audits and separate package builds.

Use the [CI runner](../scripts/ci_project.sh) for strict checks and
independent clients. [Migration evidence](acceptance.md#issue-the-result-automatically)
includes the full producer history on the clean revision.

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

### Public MCF imports and dependencies

- [`LeanGeometry.MeanCurvatureFlow`](../LeanGeometry/MeanCurvatureFlow.lean) collects `ChartArea`, `Monotonicity` and `Density`. Clients can import each separately.
- [`Monotonicity`](../LeanGeometry/MeanCurvatureFlow/Monotonicity.lean) gives center translation, exact monotonicity and rescaling identities for the original signed flow, and nonpositivity of the derivative for general vector flows. The geometric hypotheses differ. No equivalence of the interfaces is assumed.
- [`Density`](../LeanGeometry/MeanCurvatureFlow/Density.lean) re-exports `InitialGaussianDensity` on a half-open domain. This chain already includes density declarations for both signed and vector flows.
- [`Gaussian`](../LeanGeometry/MeanCurvatureFlow/Gaussian.lean) is a public Mathlib-only leaf with heat kernel definitions and calculus. The legacy `LeanGeometry.Huisken1990.Gaussian` forwards it without changing qualified names. Other Huisken and Ilmanen paths are unchanged.

The internal chain `ClassicalFlow → AtlasFlow → Monotonicity` remains intact. General vector flows use the [chart variation](../LeanGeometry/Geometry/Submanifold/Variation/Chart.lean) results in their original namespace. Separate module clients test old imports and new entries independently so the root cannot mask incomplete re-exports.

Sources · [Huisken (1990)](../papers/Huisken1990/README.md) · [GMT-stack 14.4.4](../papers/GMT-stack/README.md)

### Public Q-valued imports and dependencies

[`LeanGeometry.GMT.QValued`](../LeanGeometry/GMT/QValued.lean) collects declarations in `LeanGeometry.QValued`. For [matching distance](../LeanGeometry/GMT/QValued/Matching.lean) or the [intrinsic Sobolev definition](../LeanGeometry/GMT/QValued/Sobolev.lean) alone, import the corresponding leaf. To use the matching metric on `Sym E Q`, enable `attribute [local instance] LeanGeometry.QValued.matchingMetric`.

- **Boundary traces.** Real W¹,² functions on bounded Lipschitz domains have [scalar mean traces](../LeanGeometry/GMT/QValued/DLSSobolevTrace.lean#L68-L76). Functions of zero trace admit [smooth compactly supported approximants](../LeanGeometry/GMT/QValued/DLSSobolevTrace.lean#L54-L64). [Theorem 0.8](../LeanGeometry/GMT/QValued/DLSTheorem08.lean#L88-L97) uses [`sameTrace_iff`](../LeanGeometry/GMT/QValued/DLSTheorem08.lean#L42-L46) to turn variational trace comparison into boundary trace comparison. For boundary reconstruction [`dls_boundary_reconstruction`](../LeanGeometry/GMT/QValued/DLSBoundaryReconstruction.lean#L99) retains the original L² argument order. Use [`dls_boundary_reconstruction_all`](../LeanGeometry/GMT/QValued/DLSBoundaryReconstruction.lean#L69) for general Lᵖ.
- **From regularity to the singular set.** [Uniform energy comparison](../LeanGeometry/GMT/QValued/DLSUniformComparison.lean) gives local Hölder representatives. The [singular dimension bound](../LeanGeometry/GMT/QValued/DLSSingularInduction.lean) uses an estimate on the full multiplicity set and local splitting to induct on Q. [Isolation in the plane](../LeanGeometry/GMT/QValued/DLSIsolatedCentered.lean) also uses homogeneous classification and uniqueness of tangent maps.

The [integration client](../test/LeanGeometryTests/QValuedIntegration.lean) runs in the regular tests. Three checks run independently. [DLSMain](../test/independent/DLSMain.lean) applies the five introductory results at their expected types via the root. [QValuedAxioms](../test/independent/QValuedAxioms.lean) traverses public and private Q-valued declarations. [DLSIntrinsic](../test/independent/DLSIntrinsic.lean) traces dependencies of selected Chapter 4 and errata proofs, using Theorem 2.4 to check that it detects use of an embedding.

## Maintaining upstream source

1. **Ownership.** Put a local package in `external/<lowercase-kebab-name>`
   with a relative Lake requirement. Preserve original Lean roots, names
   and required compiler options. Resolve a single provider per module
   and definition, using shared, pinned foundations. Never put the main
   library on an upstream import path or override the search path.
   New owned mathematics belongs in `LeanGeometry/`, curated imports
   in `Imports/` and mathematical comparisons in `Bridges/`.
2. **Origin.** Follow the [maintainer index](../external/README.md).
   Pin the Git source separately from the root path resolution. Keep
   licence, NOTICE, original README, nested maps, authors and change
   markers. Review the source diff against the original blobs. Do not
   fetch, regenerate or patch local source at build time.
3. **Support.** List entry modules and their closure including test and
   proof imports in [the index](upstreams.json). Maintain every selected
   file. For a whole snapshot such as Qin, distinguish the explicitly
   built subset from the remaining archive. Recompute reachability for
   new imports, check joint imports and instance order and extend
   support before relying on a new file. Keep the archive umbrella and
   audit-only clients out of default exports.
4. **Semantics.** Verify hypotheses, quantifiers, types, constants, units,
   visibility, normalization, proof dependencies and instance selection.
   Use the [public interface comparison](public-interface.md), strict
   downstream clients and independent review. Count owned claims,
   comparisons and third-party declarations separately. An import graph
   cannot establish mathematical fidelity.
5. **Updates.** Document why a specific fix is needed, source differences,
   reverse dependencies, changed mathematics and rollback. Check pins
   and toolchain changes separately. For a replacement with Mathlib or
   Tau Ceti, first prove the original interface, test existing clients,
   then retire duplicate implementations and keep credit.

Automated checks run from the repository root.

```sh
python3 scripts/check_dependency_lock.py
python3 scripts/check_external.py --files-only
python3 scripts/check_external.py --build
lake build --wfail @ @/LeanGeometryTests
python3 scripts/check_samples.py --built
```

The offline checks cover source inventories, marked edits, pins, support
lists, documentation links and unique application lines. The Lean checks
parse imports, build precise targets, enumerate declarations by defining
module (including private and generated ones), traverse axiom dependencies
and resolve sample references in compiled clients. Verify origin separately
with the pinned upstream checkout. CI uses isolated caches. Rebuild affected
artifacts after input changes, including the `external` tree in review
fingerprints. Keep actual review and producer logs under the
[acceptance rules](acceptance.md#build-provenance).

## Version choices and integration scope

The project uses [Lean 4.36.0](../lean-toolchain). The [root lock](../lake-manifest.json) records every resolved Git revision and local path. Mathlib is pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [Lake configuration](../lakefile.toml) loads the local Qin v1.0.0 package. The local `FormalPapers` package uses only Mathlib and Tau Ceti. See the [migration record](toolchain-migration-v4.36.0.md) for changes since Lean 4.35.0 and Mathlib `56a00585` and regression checks.

| Upstream and revision | Environment and scope |
| --- | --- |
| Qin `260d78bde1734eea2c25ed8b015c254d680f481f` | The local package on Lean 4.36.0 supplies metric, Euler characteristic and simple polygon triangulation modules. LeanGeometry adapts Qin's general regularity proof for the trivial connection. [Experiments and adaptation](qin-integration.md) |
| OpenGA `91145620382c5e7d138ebaa77f921b316161b95d` | The [local package](../external/openga/UPSTREAM.md) maintains ten modules on Mathlib alone. Convergence, atomic varifolds and the mass-energy bound require explicit imports. It restores the original module prefix and retains the previous visibility and proof adjustments. [Changes](../external/openga/MODIFICATIONS.md) |
| TauCeti `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` | Release `v4.36.0` shares the root Lean and Mathlib. Native imports provide induced metrics, curve energy variation in `FirstVariation.Basic` and the trivial connection. The root does not import TauCeti's extrinsic mean curvature or varifold first variation. [Version record](upstreams.json) |
| EllipticRegularityLean `1e29da02bcc6e3c2359a5b8e0559e76d02ec4002` | Originally Lean 4.35.0-rc2 and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`. Local proofs preserve Brunn–Minkowski and the full Gaussian Poincaré Proposition 1.21 on the current pins. See the [interface comparison](elliptic-integration.md). Scott's A-free-measures is a separate candidate. [Declarations and literature](knowledge-map.md) |
| FormalPapers `91adefe6461210c45db016e24d90cbff62062886` | Shares Lean 4.36.0, Mathlib and TauCeti with the root. Tests use PaperLib modules for the projection Grassmannian, varifolds, Brakke flow, smooth mean curvature flow, submanifold first variation, monotonicity and the second fundamental form. [Integration and axiom audit](paperlib-integration.md) |
| RemovableSingularityLean `707c171f82c819c1fdc1cf8373f3be1ea1e0fc83` | The [area formula](../external/removable-singularity/UPSTREAM.md) uses Mathlib alone. It counts fibers and disjoint source charts in equal dimensions. |
| GMT Foundations `bc1a40b12ff43e48f27b9bdb966a2fd89e05be71` | The [tangent selection](../external/gmt-foundations/UPSTREAM.md) uses Mathlib and one shared Tau Ceti Lipschitz bound. Only the explicit client imports the ten-module closure. |

The public Gaussian Poincaré entry imports `LeanGeometry.Analysis.PDE.GaussianPoincare` and retains `PDE.GaussianPoincare.gaussian_poincare_full`. [Gaussian estimate and hypotheses](knowledge-map.md) · [CI](../.github/workflows/lean.yml)

**Historical compatibility tests (Lean 4.35.0).** We used TauCeti `v4.35.0+patch1` (`040e460d`). On `main-2026-12-02`, `TauCeti.Algebra.Star.PartialIsometry` lacked `Mathlib.Algebra.Order.Star.Projection`. The original OpenGA parametrization compiled but a `module` file could not import it. Scott's `Ch1Statements.GaussianPoincare` and Almgren frequency entry failed at `EuclideanBall/Topology.lean:26` and `Cutoff/Profile.lean:179` respectively. These observations explain the choices at the time. See the [upstream index](upstreams.json).

### First variation on newer dependencies

[First variation](../roadmap/gmt-and-mcf.md#first-variation) is a reason to
[test a future upgrade](../roadmap/agent-workflow.md#when-a-newer-dependency-might-help).
Keep the current pins. The varifold decomposition below was compared from source.

- [Tau Ceti v4.37.0](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Geometry/MeasureTheory/Varifold/FirstVariation/MeanCurvature.lean#L221-L231) has the decomposition.
  The [matching PaperLib version](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/lake-manifest.json)
  lacks paths used by the [joint client](../test/LeanGeometryTests/PaperLibSmoke.lean#L5-L11)
  for Brakke flow, smooth MCF and submanifold variation. The paths were
  [already absent](https://github.com/google-deepmind/formal-papers/tree/a3e4347d2b7bb56d2ce731b661b1faa28e080304/PaperLib/Geometry) before 4.37.
  Check the [Brakke comparison](../LeanGeometry/Bridges/Varifold/FirstVariation.lean#L4)
  and the [package rename](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/lakefile.toml#L1) to `PaperLib`
  against the [required module inventory](../external/paperlib/UPSTREAM.md).
  See the [three original calls and recovery limits](paperlib-integration.md#when-public-modules-disappear).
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

## Building and importing Qin

Lake reads [the complete Qin release](../external/differential-geometry/UPSTREAM.md) through a relative path. Its [1,502 supported modules](../external/differential-geometry/lakefile.toml) depend on the same Mathlib as the root. The [Poisson closure](qin-integration.md#elliptic-theory-and-integration) includes a second trivial connection with distinct Qin names. Keep the same Tau Ceti pin. Recheck [joint imports and providers](../external/differential-geometry/provenance/TAU_CETI_AUDIT.md) before adding entries.

[Riemannian](../LeanGeometry/Imports/Riemannian.lean) publicly imports the metric. Ilmanen proofs use Qin topology. [MaterialSimplicialEuler](../LeanGeometry/Ilmanen1995/MaterialSimplicialEuler.lean) uses ordinary `import` for Euler characteristic. [InscribedPolygonInsideComplex](../LeanGeometry/Ilmanen1995/InscribedPolygonInsideComplex.lean) uses `public import` for triangulation.

`QinCompat.Geometry.Connection.Trivial` and a TauCeti module imported indirectly by PaperLib used to declare the same names. Once PaperLib was integrated, the generator stopped producing the old connection. TauCeti now supplies `CovariantDerivative.trivial` and `CovariantDerivative.trivial_apply`. Replace `CovariantDerivative.trivial I M F` by `CovariantDerivative.trivial (I := I) (M := M) F`.

TauCeti gives a smoothness instance for real `C²` manifolds. [Bundles](../LeanGeometry/Imports/Bundles.lean) adapts Qin's `CovariantDerivative.trivial_contMDiff` for any nontrivially normed field, `[IsManifold I 1 M]` and order `n : ℕ∞ω`. This supplementary instance has priority 900 and uses `contMDiffAt_section_iff`. [Downstream tests](../test/LeanGeometryTests/Root.lean) check connection evaluation and inference in the general case.

Legacy Lean files also load private declarations from indirect dependencies. [Two Qin standard simplex instances](qin-integration.md) have distinct names and yield precedence to TauCeti when loaded together. Check new Qin imports transitively for name and instance conflicts, including both connection providers, section actions and tangent norms. The full Qin library and deeper Levi-Civita, curvature or characteristic class results need their own verification.
