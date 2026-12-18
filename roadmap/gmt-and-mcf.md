# Geometric measure theory and mean curvature flow

[Back to the research roadmap](README.md) · [Available imports](../docs/architecture.md#public-imports-and-compatibility) · [Current results](../docs/knowledge-map.md#topic-and-source-index)

Use [GMT-stack at 6d830a85](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/collection.json)
to locate statements and prerequisites. Cite stable tags with the revision.
The targets below guide future proofs. The choice of Lean types and the
precise comparison theorems remain open for the next design review.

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
  product space $E$. Compare [OpenGA subspaces](https://github.com/CloK-Lab/OpenGA/blob/91145620382c5e7d138ebaa77f921b316161b95d/OpenGALib/GeometricMeasureTheory/Grassmannian.lean#L28-L73),
  [PaperLib projections](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/MeasureTheory/Geometric/ProjectionGrassmannian.lean#L434)
  and [the existing two-plane model](../LeanGeometry/Ilmanen1995/SurfaceVarifold.lean).
  Check the inverse maps, topology, Borel structure and transport of
  measures before choosing a shared representation.
- On an open set $U$, a [varifold](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/varifolds.tex#L4-L34)
  is a Radon measure on position and plane. Its weight is the first
  marginal. Require finiteness on compact subsets inside $U$. Separate
  rectifiability, integer multiplicity, stationarity and curvature.
  Investigate PaperLib's stationary mass ratio theorem without adding an
  integrality hypothesis.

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
cone conditions but has density one half. Aim to identify the planes
almost everywhere on measurable countably rectifiable sets with locally
finite Hausdorff measure. Establish the blow-up theorem and uniqueness
under their actual hypotheses before transferring an integral varifold.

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

## First joint theorem

Prove [GMT-stack 14.6.2](https://aosunmath.github.io/GMT-stack/tag/8F7B94661BFD/)
for smooth closed embedded Euclidean hypersurface flows.

1. In `GMT/Varifold/Smooth`, push induced area forward by position and
   tangent plane. Identify its weight, prove rectifiability using chart
   covers, and compare smooth and approximate tangents. For embeddings
   prove equality with Hausdorff area on the image and multiplicity one.
   Retain sheet multiplicity for immersions. Check separately when their
   curvature descends to a field on the image.
2. Identify the trace mean curvature vector with the weak one and show
   that closed slices have zero singular first variation. Use Mathlib,
   Tau Ceti and Qin for compatible smooth geometry. Use the full trace
   without dividing by dimension.
3. In smooth MCF use the [normal velocity equation](../LeanGeometry/MeanCurvatureFlow/Basic.lean).
   Allow tangential velocity. Derive transport for time-dependent C¹
   tests, cancelling tangential terms by closed first variation.
4. Establish the mass and curvature bounds on compact time intervals.
   Integrate transport to prove equality for every pair of endpoints.
   Only this last comparison needs both smooth and Brakke interfaces.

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
applicable. For $U=E$, first try to derive PaperLib's predicate from
the local formulation, checking the tangent convention and integrability.
Extending by zero across a spatial boundary can introduce a singular
first variation. Keep comparison imports opt-in. Record the scope of
every proved direction. If adapting PaperLib source, cite the revision,
mark modified files, retain applicable notices and include the
[Apache 2.0 license](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/LICENSE#L90-L113)
when redistributing it.

Start with examples, then cutoffs, local mass and energy estimates,
one-sided limits, convergence and compactness. Weak Gaussian monotonicity
can proceed independently under the source's uniform entropy bound on
compact time intervals. Develop density, tangent flows and regularity
from the applicable results. Check original references for external
proofs. Use Mathlib and EllipticRegularity for PDE tools as needed.
Audit transitive axioms declaration by declaration. Track results that
depend on extra mathematical axioms as open proof obligations.

## Examples to verify

| Model | Expected check |
| --- | --- |
| Unit plane and double plane | Weight, stationarity, integer multiplicity and cancellation modulo two |
| Flat disk and half-plane edge | Singular boundary contribution and failure of unit-plane blow-up at the edge |
| Shrinking sphere | Trace sign and $R(t)^2 = R(0)^2 - 2nt$ |
| [Disappearing plane](https://aosunmath.github.io/GMT-stack/tag/DE579F937CAC/) | Allow a drop, including at a subinterval endpoint. Density one alone cannot imply unit regularity. |
| Suddenly appearing stationary plane | Exclude spontaneous creation from zero by a nonnegative test |
| Balanced triple junction of unit sheets | Stationarity can coexist with a nonzero mod-two boundary |
