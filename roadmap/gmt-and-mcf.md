# Geometric measure theory and mean curvature flow

[Back to the research roadmap](README.md) · [Available imports](../docs/architecture.md#public-imports-and-compatibility) · [Current results](../docs/knowledge-map.md#topic-and-source-index)

Use [GMT-stack at 6d830a85](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/collection.json)
to locate statements and prerequisites. Cite stable tags with the revision.
See the [source index](../papers/GMT-stack/README.md#local-gmt) for the
implemented definitions, proved comparisons and remaining hypotheses.

## Three lines of work

Keep one main Lake package. Add modules as proofs arrive. Each line can
advance independently until a theorem needs results from more than one.

| Line | Mathematical scope and dependency direction |
| --- | --- |
| Static GMT | Build on measure theory, rectifiability and area. Develop varifolds as a core subject for minimal surfaces, Allard regularity, min-max, Willmore theory and flows. Finite perimeter, currents, flat chains and Q-valued functions can develop separately. Keep static results usable without flow imports. |
| Smooth geometry and MCF | Place immersion, induced area, curvature and variation under `Geometry/Submanifold`. Use them for smooth flows without importing weak flows. Develop evolution and comparison, Gaussian geometry and entropy, self-shrinkers and translators, and graphical PDE estimates. |
| Weak MCF | Build `MeanCurvatureFlow/Brakke` on static GMT. Study mass loss and compactness. Bring smooth geometry in for the comparison theorem and flat chains for cyclicity. Connect rescaling, tangent flows and singularities to both smooth and weak theories. |

### Subject layout

The paths below describe intended homes under `LeanGeometry/`.
Create a directory when it has a result to host.

| Parent | Subjects |
| --- | --- |
| `Analysis` | Calculus, Sobolev theory, inequalities and elliptic, parabolic and regularity theory under `PDE` |
| `Geometry` | Manifolds, Riemannian geometry and submanifold geometry, including induced metrics and second fundamental forms |
| `GMT` | Hausdorff measure, density, rectifiability, area formulas, finite perimeter, currents, flat chains, varifolds, Q-valued functions and regularity |
| `GeometricAnalysis` | Minimal surfaces, constant mean curvature, min-max, Allen–Cahn and harmonic maps |
| `MeanCurvatureFlow` | Smooth flows, evolution, Gaussian integrals, monotonicity, entropy, Brakke flows, self-shrinkers, translators, graphs, tangent flows, singularities and regularity |

## Static conventions

- Use Mathlib's normalized Euclidean Hausdorff measure `μHE[m]`. For a
  measure $μ$, take the limit of $μ(B_r(x))/(ω_m r^m)$ as $r$ decreases to
  zero, where $ω_m$ is the unit ball volume. Keep upper density, lower
  density and existence of the limit separate. Check open versus closed
  balls, finiteness before converting to real numbers, scaling and the
  metric and volume used in coordinate changes.
- Start with [Tau Ceti's countable rectifiability](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/MeasureTheory/Rectifiable/Basic.lean#L47-L54).
  Supply measurability and local finiteness separately. Reuse its area
  and coarea formulas, density theorem and measurable tangent projections
  where their hypotheses apply.
- Work with unoriented $m$-planes in a finite-dimensional real inner
  product space $E$. Use `OpenGA.Grassmannian E m` for the plane and
  `Measure (E × OpenGA.Grassmannian E m)` for the joint measure. The
  [PaperLib](../LeanGeometry/Compat/Grassmannian/PaperLib.lean) and
  [surface](../LeanGeometry/Compat/Grassmannian/Surface.lean) isometries
  preserve orthogonal projections. Use them when changing representations.
- On an open set $U$, a [varifold](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/varifolds.tex#L4-L34)
  is a Radon measure on position and plane. Its weight is the first
  marginal. Require finiteness on compact subsets inside $U$. Separate
  rectifiability, integer multiplicity, stationarity and curvature.
  [Stationary mass ratios and finite density](../LeanGeometry/Compat/Varifold/Density.lean)
  already follow from PaperLib without an integrality hypothesis.

### Tangents and multiplicity

Use the [GMT-stack blow-up convention](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/rectifiability.tex#L24-L35)
for source statements about a set $M$. With $T_{x,r}(y)=(y-x)/r$, require
convergence against every continuous compactly supported test as $r$ decreases to zero

$$
r^{-m}(T_{x,r})_{\#}(\mathcal H^m\llcorner M)
\longrightarrow \mathcal H^m\llcorner P.
$$

For a weighted measure allow a positive finite multiple of that plane
measure. Scaling by $r^{-m}$ retains multiplicity. Keep density, vanishing mass
outside cones and the strong secant condition separately expressible.

Preserve [Ilmanen's two-sided density bounds](../LeanGeometry/Ilmanen1995/IntegralSurfaceVarifold.lean)
and [PaperLib's positive upper density](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/MeasureTheory/Geometric/Varifold.lean#L416-L423)
when translating cone criteria. A half-plane at its edge satisfies both
cone conditions but has density one half. The [pointwise implication](../LeanGeometry/Compat/Rectifiable/Cone.lean)
from unit blow-up to PaperLib's cone condition in positive dimension
suffices to [transfer integral varifolds](../LeanGeometry/Compat/Varifold/Integral.lean).
Uniqueness of a positive flat blow-up is proved. The next step is existence
and agreement with the cone description almost everywhere on measurable
countably rectifiable sets with locally finite Hausdorff measure.

#### Resuming the tangent-plane problem

**Open goal.** For a measurable countably $m$-rectifiable carrier $M$ with
locally finite $\mathcal H^m$, first prove that for almost every $x\in M$
there exists a plane $P$ with [unit blow-up](../LeanGeometry/GMT/Rectifiable/TangentPlane.lean).
For [`LeanGeometry.GMT.Varifold.RepresentsOn`](../LeanGeometry/GMT/Varifold/Integral.lean),
then build a measurable plane field on the ambient space and localize the
argument to an open domain. A default plane off the carrier requires
$m\leq\dim E$. The application only assumes local finiteness inside the domain.

**Available at [5d58514](https://github.com/FilSid/LeanGeometry/commit/5d58514a86dbfcc08eda4eb906f0dc36d5e5fd1f).**
The pinned Tau Ceti [measurable projection theorem](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/MeasureTheory/Rectifiable/MeasurableTangent.lean#L116-L129)
gives a cone estimate almost everywhere. Locally,
`LeanGeometry.GMT.HasUnitTangentAt.hasDensityAt` gives density one and
`LeanGeometry.Compat.approximateTangentPlaneAt_of_unit` gives the cone
condition for $m>0$. The [half-plane edge test](../test/LeanGeometryTests/TangentConeCompat.lean)
rules out the pointwise converse from the cone condition alone. It leaves
the almost-everywhere question open. Recheck the local implications and
counterexample from the root with

```sh
lake env lean -DautoImplicit=false -DwarningAsError=true test/LeanGeometryTests/TangentConeCompat.lean
```

**Next proposed lemma.** For measurable $N\subseteq M$ with locally finite
area at $x$, transfer unit blow-up at $x$ from $N$ to $M$ when
$\mathcal H^m((M\setminus N)\cap B_r(x))=o(r^m)$ as $r\downarrow 0$.
For a test supported in $B_R(0)$, bound the error by its supremum norm
times the omitted area in $B_{Rr}(x)$ divided by $r^m$. Test with a plane
and an extra set at positive distance from $x$. For the application, prove
blow-up on the chart pieces inside $M$ and adapt Tau Ceti's
[closed-ball estimate for the omitted area](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/MeasureTheory/Rectifiable/MeasurableTangent.lean#L141-L154)
to this normalization.

**Prior attempt to inspect before proving the transfer.** [Tau Ceti
PR #58039](https://github.com/TauCetiProject/TauCeti/pull/58039) closed
without merging. Its [remainder estimate and patch lemma](https://github.com/TauCetiProject/TauCeti/blob/097e09d2cdd55889380f62f15a1ad3b6e73136b0/TauCeti/Geometry/MeasureTheory/Rectifiable/Tangent/BlowUp.lean#L256-L331)
use the closed-ball volume ratio and assume local finiteness throughout
the ambient space. The module is absent at our pin. Compare the argument
with our [localization to a finite neighborhood](../LeanGeometry/GMT/Rectifiable/Density.lean#L37-L69)
to preserve the pointwise hypothesis. Check the plane representation and
normalization first. This is a proof idea awaiting verification.

### First variation

Define first variation on compactly supported C¹ fields by integrating
tangential divergence. Under locally bounded first variation, establish a
local vector Radon measure representation and its decomposition

$$
\delta V = -H\,\|V\| + \sigma, \qquad |\sigma| \perp \|V\|.
$$

Here $H$ is locally integrable against the weight and unique up to weight-null
sets. Keep vanishing singular part and normality separate. A flat disk has
zero interior curvature and a nonzero boundary contribution. The boundaryless
Brakke case requires the full identity with $σ=0$.
The [current interface](../LeanGeometry/GMT/Varifold/FirstVariation.lean)
writes the singular vector measure as a unit field times its variation.
It proves that such a decomposition implies local boundedness. Existence
from local boundedness and uniqueness still need proofs.

**Upstream candidate.** Tau Ceti at `29f3df2` has a
[decomposition theorem](https://github.com/TauCetiProject/TauCeti/blob/29f3df25f8ea30b06c34d3f8eeb97136f1b83b55/TauCeti/Geometry/MeasureTheory/Varifold/FirstVariation/MeanCurvature.lean#L221-L231).
Our [pinned version](../lake-manifest.json) at `d91980b` lacks this module.
Before adapting the proof, compare the open-set subtype, plane model,
weight measure and compactly supported test fields with our ambient
formulation. The boundary term and the sign of the curvature must agree.

**Version comparison.** The same file is in
[Tau Ceti v4.37.0](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Geometry/MeasureTheory/Varifold/FirstVariation/MeanCurvature.lean#L221-L231),
the revision [PaperLib used with Mathlib v4.37.0](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/lake-manifest.json).
Before a [migration trial](agent-workflow.md#when-a-newer-dependency-might-help),
locate replacements for the Brakke flow, smooth MCF and submanifold
variation imports in the [joint client](../test/LeanGeometryTests/PaperLibSmoke.lean#L5-L11).
Those paths are absent from that PaperLib tree and were already absent
[just before its move to 4.37](https://github.com/google-deepmind/formal-papers/tree/a3e4347d2b7bb56d2ce731b661b1faa28e080304/PaperLib/Geometry).
The Brakke import also supports the [local comparison](../LeanGeometry/Compat/Varifold/FirstVariation.lean#L5).
The [new package name](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/lakefile.toml#L1)
`PaperLib` affects our [checkout](../scripts/prepare_paperlib_checkout.py#L39-L40)
and [lock checks](../scripts/check_dependency_lock.py#L62-L70).
For [trace charts](../LeanGeometry/GMT/QValued/DLSTraceChart.lean#L123-L142),
try [`GraphFlattening.Basic`](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Analysis/Calculus/GraphFlattening/Basic.lean)
in place of the old Tau Ceti path. These are source checks only.

**Temporary backport option.** Keep the current pins. A direct copy of
[`MeanCurvature.lean`](https://github.com/TauCetiProject/TauCeti/blob/29f3df25f8ea30b06c34d3f8eeb97136f1b83b55/TauCeti/Geometry/MeasureTheory/Varifold/FirstVariation/MeanCurvature.lean#L1-L18)
would lack `TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Measure`,
`TauCeti.MeasureTheory.Integral.Bochner.WithDensity` and
`TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv` on the current pin.
By module path the recursive difference includes the target and totals
15 files (4,735 lines) between the 4.36 and 4.37 snapshots. The minimal
port could be much smaller. If this blocks research before an upgrade,
first try adapting the 137-line [vector representation argument](https://github.com/TauCetiProject/TauCeti/blob/46fa192d0b4b90fff4019e1acb9c7e739fa4e64c/TauCeti/Analysis/Distribution/Mass/Polar/Vector.lean#L91-L227)
to the pinned [polar density](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Distribution/Mass/PolarDensity.lean#L211-L271).
Check approximation on a common compact set for C¹ tests, integrability of
both terms, singularity and the unit field. Test a flat disk with boundary.
This option is unproved here. For any copied code, record the source paths
and revision, retain the relevant notices, mark modifications and include
the [Apache 2.0 license](https://github.com/TauCetiProject/TauCeti/blob/29f3df25f8ea30b06c34d3f8eeb97136f1b83b55/LICENSE#L89-L128).
Replace the adaptation once an upstream version passes the same client tests.

## First joint theorem

**Open goal.** [GMT-stack 14.6.2](https://aosunmath.github.io/GMT-stack/tag/8F7B94661BFD/)
asks how the classical evolution law for a smooth closed embedded
Euclidean hypersurface appears in the weak theory. Prove that its area
measures give an [integral Brakke flow](#local-integral-brakke-flow)
and that the inequality is an equality on every compact time interval.
The [source proof](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/brakke-flow.tex#L24-L29)
is short. The following milestones spell out the mathematical work.

| Milestone | What would establish it? |
| --- | --- |
| Area of a slice | Push induced area forward by position and tangent plane. Use chart covers to prove rectifiability and compare smooth and approximate tangents. For an embedding identify the weight with Hausdorff area on the image and prove multiplicity one. |
| Curvature of a slice | Identify the full trace mean curvature with the normal weak curvature. Prove the first variation identity with no boundary term. The smooth argument can do this directly without the general [decomposition theorem](#first-variation). |
| Transport | Starting from the [normal velocity equation](../LeanGeometry/MeanCurvatureFlow/Basic.lean), prove the formula for time-dependent C¹ tests. Allow tangential motion and cancel its terms by closed first variation. |
| Full comparison | Use common measurable witnesses, verify the local mass and curvature energy bounds on compact time intervals, justify integrability and integrate transport between arbitrary endpoints. Check every condition of the definition as well as equality. |

**Where to resume.** Fix a time $t$. Write $F_t$ for position, $T_t$
for the tangent plane and $dA_t$ for [induced area](../LeanGeometry/MeanCurvatureFlow/Material.lean).
For $V_t=(F_t,T_t)_{\#}dA_t$, forgetting the plane gives
$\lVert V_t\rVert=(F_t)_{\#}dA_t$. The [Lean example](research-planning.md#weight-of-a-smooth-slice)
gets position measurability from smoothness. It assumes the plane map
is almost everywhere measurable for $dA_t$.

**Next test.** Construct the tangent plane from the image of the slice
differential. Check independence of charts and supply the measurability
proof to that example. Look first at the [two-dimensional construction](../LeanGeometry/Ilmanen1995/MaterialSurfaceVarifold.lean#L159)
and [continuity of the normal projection applied to a vector](../LeanGeometry/GMT/MeanCurvatureFlow/GaussianDissipationContinuity.lean).
Test on an embedded sphere. The marginal identity alone cannot detect
multiple covers. For immersions retain the sheet count and check separately
when curvature descends to the image. Keep reusable static results under
`GMT/Varifold/Smooth`.

## Local integral Brakke flow

Follow [GMT-stack 14.6.1](https://aosunmath.github.io/GMT-stack/tag/E7CE50A27004/).
Keep the actual Radon weight at **every** time in the interval, including
jump times. Require weak measurability. For almost every time it is the
weight of an integral varifold with no singular first variation and with
normal mean curvature. Provide a measurable spacetime curvature field
and justify the integrals against the time-dependent measures.

For each compact spatial set inside the open domain and each compact
time interval require a uniform mass bound over **all** its times and
finite spacetime curvature energy there. On **every** compact subinterval
$[a,b]$, use C¹ tests nonnegative on the slab and supported there in a
common compact subset of $U$. Require

$$
\mu_b(\phi(\cdot,b))-\mu_a(\phi(\cdot,a))
\leq \int_a^b\int_U
(\partial_t\phi+\nabla\phi\cdot H_t-\phi|H_t|^2)\,d\mu_t\,dt.
$$

Time continuity, unit regularity, mod-two cyclicity and entropy bounds
are separate properties.

[PaperLib's flow](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Geometry/BrakkeFlow/IntegralBrakkeFlow.lean#L643-L655)
uses the whole space, time-integrated mass and globally nonnegative
compactly supported tests. Reuse its open-domain static results where
applicable. For $U=E$, [the forward comparison](../LeanGeometry/Compat/Brakke/PaperLib.lean)
derives PaperLib's predicate from the local formulation. The converse
is open. Extending by zero across a spatial boundary can introduce a singular
first variation. Keep comparison imports opt-in. Record the scope of
every proved direction. If adapting PaperLib source, cite the revision,
mark modified files, retain applicable notices and include the
[Apache 2.0 license](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/LICENSE#L90-L113)
when redistributing it.

Keep the local hypersurface definition as the working interface. If a
specific application requires a more general flow, recover these local
results as corollaries with the same endpoint and test conventions.

After the plane examples, develop cutoffs, local mass and energy estimates,
one-sided limits, convergence and compactness. Weak Gaussian monotonicity
can proceed independently under the source's uniform entropy bound on
compact time intervals. Develop density, tangent flows and regularity
from the applicable results. Check original references for external
proofs. Use Mathlib and EllipticRegularity for PDE tools as needed.
Audit transitive axioms declaration by declaration. Track results that
depend on extra mathematical axioms as open proof obligations.

## Examples and remaining checks

Compare [the source argument and compiled proofs for the disappearing plane](../examples/proof-view/README.md).
The example keeps the remaining generalization visible.

| Model | Expected check |
| --- | --- |
| Unit plane and double plane | Unit linear plane weight, stationarity and integrality proved. Double-plane blow-up checked. Mod-two cancellation remains open. |
| Flat disk and half-plane edge | [Half-plane edge](../test/LeanGeometryTests/TangentConeCompat.lean) checked. The disk boundary term remains open. |
| Shrinking sphere | Trace sign and $R(t)^2 = R(0)^2 - 2nt$ |
| [Disappearing plane](https://aosunmath.github.io/GMT-stack/tag/DE579F937CAC/) | Proved for a unit linear plane at any jump time. Extend to affine planes of positive integer multiplicity and check unit regularity separately. |
| Suddenly appearing stationary plane | [Excluded for the same unit linear plane](../test/LeanGeometryTests/BrakkePlane.lean) by a nonnegative test at the jump endpoint. |
| Balanced triple junction of unit sheets | Stationarity can coexist with a nonzero mod-two boundary |
