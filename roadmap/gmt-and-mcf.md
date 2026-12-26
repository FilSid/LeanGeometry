# Geometric measure theory and mean curvature flow

[Back to the research roadmap](README.md) · [Available imports](../docs/architecture.md#public-imports-and-compatibility) · [Current results](../docs/knowledge-map.md#topic-and-source-index)

Use [GMT-stack at 6d830a85](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/collection.json)
to locate statements and prerequisites. Cite stable tags with the revision.
See the [source index](../papers/GMT-stack/README.md#local-gmt) for the
implemented definitions, proved comparisons and remaining hypotheses.

## P9 research sequence

This is the research plan after [P8.5](p8-architecture.md). Keep the
existing GMT-stack revision and paper indexes as the source of statements.
Update the starting point with the usable results and gaps from
[P7.5](p7-upstreams.md#p75-upstream-trials) and the interfaces actually
available after integration. Apply the [W2 and W3 checks](p8-workflow.md)
to each delivery. Record the source, public statement, independent use,
evidence and remaining limits for each result.

**P9.1 · First joint theorem.** Pursue unit tangents almost everywhere on
rectifiable sets, smooth embedded area and first variation on the static
side. In parallel prove transport for time-dependent tests and integrate
in time. Use the [M1–M4 comparison](#first-joint-theorem) to prove
[GMT-stack Proposition 14.6.2](../papers/GMT-stack/README.md#local-brakke-flow)
for smooth closed embedded MCF, including equality in the integral Brakke
inequality. Require only the prerequisites of the chosen proof. Schedule
regularity, singularities and blow-ups as results become available.

**P9.2 · Extractions as theory matures.** Use the
[Ilmanen dependency table](README.md#2-migrate-as-the-corresponding-theory-becomes-available).
Recheck each batch against its paper clients. Preserve the original
shrinker test class. These batches and P9.3 may proceed alongside P9.1.

**P9.3 · Open questions from review.**

- Recheck [Theorem 3, equation (10)](../papers/Ilmanen1995/README.md#corrected-theorem-3)
  for a result using only area control at radii `1 ≤ s ≤ R`. If absent,
  try restricting the radial estimate, then pass through absorption, the
  proper case and relative ball exhaustion to the public entry. Test a
  client with just that interval, `ε = 1`, open-ball endpoints and an
  infinite upper bound. Recover the old interface from the stronger one.
  Keep the scope correction in P7.1a distinct from this open proof (F1).
- For [PR #29](https://github.com/FilSid/LeanGeometry/pull/29), recheck
  the contribution branch, accepted content and printed text before using
  any result. Track R63, regular fibres, Theorem 4 and restricted versions
  of Theorems 1 and 2 separately. Follow W2 for filling punctures, uniform
  constants, diffeomorphisms on the specified regions and initial
  embeddedness without compactness. Keep individual graphs, separation,
  limit extraction and singularity exclusions in the paper context.
  Change coverage only on new evidence. The PR remains with its authors.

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
  [PaperLib](../LeanGeometry/Bridges/Grassmannian/PaperLib.lean) and
  [surface](../LeanGeometry/Bridges/Grassmannian/Surface.lean) isometries
  preserve orthogonal projections. Use them when changing representations.
- On an open set $U$, a [varifold](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/varifolds.tex#L4-L34)
  is a Radon measure on position and plane. Its weight is the first
  marginal. Require finiteness on compact subsets inside $U$. Separate
  rectifiability, integer multiplicity, stationarity and curvature.
  [Stationary mass ratios and finite density](../LeanGeometry/GMT/Varifold/Stationary.lean)
  already follow from PaperLib without an integrality hypothesis.

### Tangents and multiplicity

Use the [GMT-stack blow-up convention](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/rectifiability.tex#L24-L35)
for source statements about a set $M$. Write $\operatorname{map}(f,\mu)$ for the pushforward of $\mu$ by $f$. With $T_{x,r}(y)=(y-x)/r$, require
convergence against every continuous compactly supported test as $r$ decreases to zero

$$
r^{-m}\operatorname{map}(T_{x,r},\mathcal H^m\llcorner M)
\longrightarrow \mathcal H^m\llcorner P.
$$

For a weighted measure allow a positive finite multiple of that plane
measure. Scaling by $r^{-m}$ retains multiplicity. Keep density, vanishing mass
outside cones and the strong secant condition separately expressible.

Preserve [Ilmanen's two-sided density bounds](../LeanGeometry/Ilmanen1995/IntegralSurfaceVarifold.lean)
and [PaperLib's positive upper density](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/MeasureTheory/Geometric/Varifold.lean#L416-L423)
when translating cone criteria. The [pointwise implication](../LeanGeometry/Bridges/Rectifiable/Cone.lean)
from unit blow-up to PaperLib's cone condition in positive dimension
suffices to [transfer integral varifolds](../LeanGeometry/Bridges/Varifold/Integral.lean).
Positive flat blow-ups are unique.

#### Resuming the tangent-plane problem

**P7.5 evidence.** The [codimension-one test](../test/LeanGeometryTests/GMTTangent.lean)
derives almost-everywhere existence and uniqueness in Euclidean n-space
for n ≥ 2 on an open domain, assuming a Borel carrier, Tau Ceti
rectifiability and finite area on compact subsets inside the domain.
[GMT Foundations](../external/gmt-foundations/UPSTREAM.md) supplies the
blow-up proof. This test defines no public LeanGeometry theorem.
The [area client](../test/LeanGeometryTests/AreaFormula.lean) verifies
weighted multiplicity in equal dimensions with a critical point.
The higher-codimension Gram Jacobian argument remains separate.

**General goal.** For a measurable countably $m$-rectifiable carrier $M$ with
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
condition for $m\gt 0$. The [half-plane edge](../test/LeanGeometryTests/TangentConeCompat.lean)
has both cone bounds but density one half. The pointwise converse needs
more hypotheses. The general almost-everywhere conclusion still needs a supported proof on the pins.

**Pointwise transfer is available.** Import
[`LeanGeometry.GMT.Rectifiable.TangentTransfer`](../LeanGeometry/GMT/Rectifiable/TangentTransfer.lean).
For Borel $N\subseteq M$, use `ht.of_subset_of_tendsto_sdiff` with
`ht : HasUnitTangentAt N x P`, finite area of $M$ near $x$ and
$\mathcal H^m((M\setminus N)\cap B_r(x))=o(r^m)$ as $r\downarrow 0$.
The [crossing lines test](../test/LeanGeometryTests/TangentTransfer.lean)
shows why $O(r^m)$ fails. The theorem works on our pins without the
unmerged [Tau Ceti PR #58039](https://github.com/TauCetiProject/TauCeti/pull/58039).

**General route.** Reassess the later Tau Ceti blow-up theorem once
the shared dependency provides it. The [isolated port](../docs/p7-verification.md#upstream-trials--2026-12-26)
requires extra lemmas and a single module root. Relate its measurable
projection to the unique unit tangent and prove the required localization.
Keep the following transfer argument as an alternative.

**Resume on one piece.** For a Borel piece $N$ of a locally finite Borel
carrier, [`ae_transfer_on_piece`](../test/LeanGeometryTests/TangentTransfer.lean)
is a private test. It transfers a tangent **given on the piece**. It gets
the omitted-area limit almost everywhere on $N$ using
[Tau Ceti's closed-ball estimate](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/MeasureTheory/Rectifiable/MeasurableTangent.lean#L141-L154).
It bounds the open ball from above, so no null-sphere assumption is needed.
Show unit blow-up on the pieces themselves, for example first on a Borel
subset of a regular graph at its area density points. Justify a countable
cover up to null sets, then take the union of the exceptional sets. For
the source's larger class of Hausdorff-measurable sets, justify replacement
by Borel representatives and invariance of the restricted measures.

### First variation

Define first variation on compactly supported C¹ fields by integrating
tangential divergence. Under locally bounded first variation, establish a
local vector Radon measure representation and its decomposition

$$
\delta V = -H\thinspace \Vert V\Vert+ \sigma, \qquad |\sigma| \perp \Vert V\Vert.
$$

Here $H$ is locally integrable against the weight and unique up to weight-null
sets. Keep vanishing singular part and normality separate. A flat disk has
zero interior curvature and a nonzero boundary contribution. The boundaryless
Brakke case requires the full identity with $σ=0$.
The [current interface](../LeanGeometry/GMT/Varifold/FirstVariation.lean)
writes the singular vector measure as a unit field times its variation.
It proves that such a decomposition implies local boundedness. Existence
from local boundedness and uniqueness still need proofs.

**Next test.** Compare [Tau Ceti's decomposition](https://github.com/TauCetiProject/TauCeti/blob/29f3df25f8ea30b06c34d3f8eeb97136f1b83b55/TauCeti/Geometry/MeasureTheory/Varifold/FirstVariation/MeanCurvature.lean#L221-L231)
with our open domain, plane model, weight and compactly supported C¹ tests.
Check the sign and boundary term on a flat disk. The module is missing at
[our pin](../lake-manifest.json). If this blocks work, try the
[polar density approach](../docs/architecture.md#first-variation-on-newer-dependencies)
on the pins. Check approximation on a common compact set, integrability,
singularity and the unit field. Both routes remain unverified here.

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
| M1. Area of a slice | Push induced area forward by position and tangent plane. Use chart covers to prove rectifiability and compare smooth and approximate tangents. For an embedding identify the weight with Hausdorff area on the image and prove multiplicity one. |
| M2. Curvature of a slice | Identify the full trace mean curvature with the normal weak curvature. Prove the first variation identity with no boundary term. The smooth argument can do this directly without the general [decomposition theorem](#first-variation). |
| M3. Transport | Starting from the [normal velocity equation](../LeanGeometry/MeanCurvatureFlow/Basic.lean), prove the formula for time-dependent C¹ tests. Allow tangential motion and cancel its terms by closed first variation. |
| M4. Full comparison | Use common measurable witnesses, verify the local mass and curvature energy bounds on compact time intervals, justify integrability and integrate transport between arbitrary endpoints. Check every condition of the definition as well as equality. |

**Resume M1.** The [registered fixed-time slice test](research-planning.md#fixed-time-slice)
constructs a continuous material plane $T_t$ for every $t\in I$, including
endpoints. It verifies $T_t(c(x))=\operatorname{range}D(F_t\circ c)(x)$ in
every material chart and $\lVert\operatorname{map}((F_t,T_t),dA_t)\rVert=\operatorname{map}(F_t,dA_t)$.
This counts sheets. The [carrier test](../test/LeanGeometryTests/SliceRectifiability.lean)
covers the entire image by Lipschitz images of closed Euclidean balls.
On a compact material space a common radius suffices for the finite atlas.
The image is Borel, countably $n$-rectifiable and has finite normalized
Hausdorff measure. This uses `A.immersion t ht` even at an endpoint.
The sphere test uses its static inclusion.

If $F_t$ is injective at this time, `exists_ambient_slice_plane` extends
the material field to a Borel field $Q$ continuous on the image.
The graph identity $\operatorname{map}((F_t,T_t),dA_t)=\operatorname{map}((\mathrm{id},Q),\operatorname{map}(F_t,dA_t))$
still uses pushforward area. Both files are tests with private declarations.
Run `lake build --wfail +LeanGeometryTests.SliceRectifiability`.

**Next test.** For an embedding, identify $\operatorname{map}(F_t,dA_t)$ with normalized
Hausdorff measure restricted to the image. Start with
[`inducedMeasure_restrict`](../LeanGeometry/Huisken1990/InducedMeasure.lean#L118)
on each chart. The [Gram area formula](../LeanGeometry/Ilmanen1995/ImmersedChartAreaFormula.lean#L250)
and [embedded part identity](../LeanGeometry/Ilmanen1995/EmbeddedPartArea.lean#L84)
give two-dimensional models. Compare the chart Gram density
after changing from sup-norm to Euclidean coordinates with the Jacobian
in the area formula. A multiple cover counts sheets even when its image
has finite area. The [unit blow-up and graph conditions](../LeanGeometry/GMT/Varifold/Integral.lean#L26-L40)
still need proof. Pointwise choice of $Q$ at each time gives no joint
measurability. Keep curvature descent for immersions separate.

For M3, the [Gaussian argument](../LeanGeometry/GMT/MeanCurvatureFlow/GeneralGaussianMonotonicity.lean)
already combines chart transport, closed first variation and a partition
of unity. The test there is a Gaussian. General time-dependent tests and
the joint Borel curvature witness required for M4 remain separate steps.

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
(\partial_t\phi+\nabla\phi\cdot H_t-\phi|H_t|^2)\thinspace d\mu_t\thinspace dt.
$$

Time continuity, unit regularity, mod-two cyclicity and entropy bounds
are separate properties.

[PaperLib's flow](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Geometry/BrakkeFlow/IntegralBrakkeFlow.lean#L643-L655)
uses the whole space, time-integrated mass and globally nonnegative
compactly supported tests. Reuse its open-domain static results where
applicable. For $U=E$, [the forward comparison](../LeanGeometry/Bridges/Brakke/PaperLib.lean)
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
| [Disappearing plane](https://aosunmath.github.io/GMT-stack/tag/DE579F937CAC/) | [Positive integer weights on a linear hyperplane](../papers/GMT-stack/README.md#local-brakke-flow) checked at any jump time. Extend to translated affine planes and check unit regularity separately. |
| Suddenly appearing stationary plane | [Excluded for the same unit linear plane](../test/LeanGeometryTests/BrakkePlane.lean) by a nonnegative test at the jump endpoint. |
| Balanced triple junction of unit sheets | Stationarity can coexist with a nonzero mod-two boundary |
