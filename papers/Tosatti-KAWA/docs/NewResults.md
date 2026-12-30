# From the terminal time problem in Section 3 to volume growth in Section 6

This page distinguishes proved mathematical consequences, estimates still to be derived from the original hypotheses and corrections proposed by the project. Numbering follows [Tosatti’s lecture notes, v5](https://arxiv.org/pdf/1508.04823v5). The [itemized checklist](Checklist.md) counts conclusions in the original text. New lemmas with independent applications do not add to the count of original theorems.

## 1. The growth exponent in Section 6

Let $X$ be a nonempty compact Kähler manifold of complex dimension $n$ with initial Kähler form $\omega_0$. Following [pp. 78–79 of the notes](https://arxiv.org/pdf/1508.04823v5#page=78), write $V(t)=\int_X\omega(t)^n$. The real Riemannian volume is $V(t)/n!$.

For a nef class $c$ and any representative $a$, set

$$
I_j=\int_X\omega_0^{n-j}\wedge a^j,\qquad
\nu(c)=\max\lbrace j\in\lbrace0,\ldots,n\rbrace:I_j\ne0\rbrace.
$$

We use [McCleerey’s mixed intersection definition following (1.1)](https://intlpress.com/site/pub/files/_fulltext/journals/pamq/2018/0014/0003/PAMQ-2018-0014-0003-a009.pdf#page=2). See also the [public preprint](https://arxiv.org/abs/1905.02858). That paper discusses the boundary of the pseudoeffective cone. The definition above also allows $j=n$. Lean’s finite supremum function can be evaluated on every class. The project interprets it as numerical dimension only for nef classes on nonempty compact Kähler manifolds and makes no extension to general pseudoeffective classes.

- The [mixed intersection numbers](../../../LeanGeometry/Geometry/Kahler/Intersections.lean) use the alternating top-degree wedge product with a set of $j$ slots. [Coefficient extraction](../../../LeanGeometry/Geometry/Kahler/MixedPolynomial.lean#L23) gives $\binom nj I_j$ and proves that $I_j$ is independent of the choice of $a$.
- [Monotonicity](../../../LeanGeometry/Geometry/Kahler/VolumeMonotonicity.lean) gives a uniform volume comparison constant for the same nef ray with two backgrounds. The constant is chosen before the slope and time. Together with [estimates for positive polynomials](../../../LeanGeometry/Analysis/Polynomial/PositivePolynomial.lean), this proves [independence of the numerical dimension from the background](../../../LeanGeometry/Geometry/Kahler/NumericalDimension.lean#L101), as well as $\nu(c)=0$ if and only if $c=0$ and $\nu(c)=n$ if and only if the nef class is big.
- Given a Kähler–Ricci flow on $[0,\infty)$, the class $c=-c_1(X)$ is automatically nef. Set $d=\nu(c)$ and take $[a]=c$, keeping the factor $2\pi$ separate from $a$. The [theorem on the leading term and remainder](../../../LeanGeometry/KahlerRicciFlow/CanonicalGrowth.lean#L57) gives $I_d\gt 0$ and

$$
V(t)=\binom nd(2\pi)^d I_d t^d+O(t^{d-1}).
$$

If $d=0$ the remainder vanishes identically. For each prescribed natural number $k$, the following three conditions are equivalent. The constants in the bounds may differ.

1. $k=\nu(-c_1(X))$.
2. $\exists C\gt 0,\ \forall t\ge 0,\ C^{-1}(1+t)^k\le V(t)\le C(1+t)^k$.
3. $\exists C\gt 0,\ \forall t\ge 1,\ C^{-1}t^k\le V(t)\le Ct^k$.

[Both implications and independence from the initial data](../../../LeanGeometry/KahlerRicciFlow/NumericalGrowth.lean#L22) hold directly for the actual flow. See the [leading term test](../../../test/LeanGeometryTests/Kahler/Integration/Checks/CanonicalGrowth.lean) and the [tests of quantifiers and equivalences](../../../test/LeanGeometryTests/Kahler/Integration/Checks/NumericalDimension.lean).

**Relation to Conjecture 6.3.** The notes use Kodaira dimension $\kappa(X)$ and state the unshifted power bound down to $t=0$. The project [proves for every given immortal flow on a nonempty manifold](../../../LeanGeometry/KahlerRicciFlow/CanonicalGrowth.lean#L49) that the upper bound at time zero with a positive integer exponent contradicts $V(0)\gt 0$. The two treatments of time above are corrections proposed by the project. Lean has yet to supply an explicit geometric counterexample with $\kappa\gt 0$ or a proof of $\kappa\ge0$, $\kappa=\nu$ or the abundance conjecture. The result for 6.3 is still partial.

Proposition 6.4 needs none of these additional conclusions. The [direct proof](../../../LeanGeometry/KahlerRicciFlow/CalabiYau.lean) covers all complex dimensions and allows disconnected manifolds. For $n\ge2$, the [specialization to the quadratic mixed term in the notes](../../../LeanGeometry/KahlerRicciFlow/IntersectionGrowth.lean) deduces from boundedness of the actual total volume that the quadratic mixed intersection number of the canonical class and the first Chern class both vanish. This includes the argument for choosing two slots. The proof first uses the Poisson equation on each component and trace rigidity to show that the class vanishes, then deduces vanishing of all positive-degree mixed terms. An [independent client](../../../test/LeanGeometryTests/Kahler/Integration/Checks/Growth.lean) checks this direction.

## 2. Short-time existence in Theorem 3.5

The [initial compatibility argument](../../../LeanGeometry/KahlerRicciFlow/InitialJets.lean) determines initial derivatives of arbitrary order from the equation and constructs a smooth trial potential before any actual solution is given. The [coordinate version of (3.7)](../../../LeanGeometry/KahlerRicciFlow/ShiftJets.lean#L489) proves convergence of shifts of the actual log-determinant residual in the parabolic Hölder norm on a fixed finite cover by compact chart sets. The cover stays fixed while the smooth trial potential can depend on the prescribed order. See the [independent test](../../../test/LeanGeometryTests/Kahler/Lecture/Checks/ShiftJets.lean). Open steps include comparison with the norm defined in the notes by background covariant derivatives and parallel transport, construction of the corresponding Banach spaces, the linear parabolic initial value isomorphism and regularity of the nonlinear solution. Short-time existence for arbitrary initial data remains unproved.


### Closed cylinders and the nonlinear step

[Tosatti v5, pp. 14–16](https://arxiv.org/pdf/1508.04823v5#page=14) uses one
trial potential, one initial condition and one delayed forcing in equations
(3.6)–(3.11). At order two the target has parabolic order zero. The
[forcing space](../../../LeanGeometry/KahlerRicciFlow/ChartForcing.lean)
is a closed graph of global values and weighted chart differences, with
both comparisons to the finite sum of chart gauges. Its weights are
`(dist(z,z')² + |t−t'|)^(α/2)`. The shift uses the smooth trial with
vanishing residual at zero. Norm continuity of translations on the
entire large Hölder space would be false.

[Linearization](../../../LeanGeometry/KahlerRicciFlow/MetricLinearization.lean)
first lifts the determinant polynomial and logarithm into the graph norm.
It descends the real logarithm of the ratio of real parts using the actual
chart Jacobians. For Hermitian perturbations,
[uniform positivity](../../../LeanGeometry/KahlerRicciFlow/MetricPerturbation.lean)
holds on a common neighborhood. The derivative is the time component minus
the real trace of the inverse trial matrix times the Levi matrix, together
with the trace at zero. The initial component only needs to detect zero.
The [comparison estimate](../../../LeanGeometry/KahlerRicciFlow/LinearHeatBound.lean)
bounds the absolute value of a linear solution by the initial bound plus
time times the forcing bound. It gives injectivity, with no existence
assumption. The bounded inverse theorem then needs surjectivity.

[TrialHeat](../../../LeanGeometry/KahlerRicciFlow/TrialHeat.lean) chooses the
dilation, cover, extended time and trial before the exponent and the spaces.
The [client](../../../test/LeanGeometryTests/TrialHeat.lean) checks that a
single variation gives positive matrices throughout the unit cylinder and
that the sum with the trial satisfies the scalar equation on a common
closed interval. The derivative at zero follows from time continuity and
the fundamental theorem of calculus. The logarithm is split into the trial
logarithm and the log determinant ratio. The variation need not be smooth.

[PotentialDomain](../../../LeanGeometry/KahlerRicciFlow/PotentialDomain.lean)
constructs a complete submodule with zero initial trace. It keeps the value
and first and second real spatial derivatives in the uniform norm. The
time derivative and complex Levi entries carry the weighted difference
norm. Derivatives are identified on open subcharts containing the compact
sets on which the weights are measured. Uniform convergence of the
derivative fields, pointwise convergence and the time integral identity
give closedness. The [limit test](../../../test/LeanGeometryTests/PotentialDomain.lean)
recovers a genuine second derivative from convergence in the product space.

[DomainRealization](../../../LeanGeometry/KahlerRicciFlow/DomainRealization.lean)
shows that function values determine every jet. It supplies the bounded
time projection and proves C² regularity in arbitrary charts.
[HeatLift](../../../LeanGeometry/KahlerRicciFlow/HeatLift.lean) identifies
the two graph entries of the actual Levi matrix and assembles them into
a bounded real linear operator on this domain.

[HeatDomain](../../../LeanGeometry/KahlerRicciFlow/HeatDomain.lean)
uses the compact cover to choose larger open subcharts with compact
closures inside the chart targets. It applies the trial argument on the
concrete graph, with a trivial trace space since all variations vanish at
zero. For each exponent between zero and one it only assumes that every
chart forcing admits a single variation solving the linear equation
simultaneously in every chart. The [client](../../../test/LeanGeometryTests/HeatDomain.lean)
checks the closed interval and the full quantifier order.

[HeatRecovery](../../../LeanGeometry/KahlerRicciFlow/HeatRecovery.lean)
moves the determinant density from the chosen cover to arbitrary charts
by cancelling the common Jacobian factor. The [combined application](../../../test/LeanGeometryTests/HeatRecovery.lean)
retains one and the same variation for positivity, the initial trace,
the equation and recovery of a unique solution. If the sum of the trial
and this variation is smooth on a shorter interval [0,T), the geometric
solution with the original initial metric has lifetime at least T/c.
No smoothness at the delayed forcing interface is needed.

The comparison source [Amann v2, Theorem 1.23](https://arxiv.org/pdf/1602.02232v2#page=11)
treats little Hölder spaces in its Hölder case. Applying it directly to
the large chart forcing graph would require a separate argument. Tosatti
cites Krylov [47], Chapter 8. No cited analytic result is used as an axiom.

The intrinsic norm comparison for (3.7), full initial data in (3.10),
autonomous solvability, spatial regularity and unconditional existence
are still open. The perturbation entry is **partial**. No numbered claim
has moved to proved.

### Smooth approximation and time regularity in Theorem 3.5

At order two the [linear client](../../../test/LeanGeometryTests/HeatApproximation.lean)
now reaches the same positive solution from three hypotheses on the
fixed trial metric. Forcing terms do not have to vanish initially.

1. Solve the zero-trace equation for every globally smooth scalar forcing.
2. Bound the graph norm at α by a constant times the forcing norm.
3. Bound the difference of two solutions at α/2 by a constant times the
   norm of the difference of their right sides at α/2.

The second and third assumptions are estimates on the concrete potential
graph. The graph measures real spatial derivatives uniformly, and the time
derivative and Levi entries in the chart Hölder norm. The constants are
chosen before all inputs and all approximation scales. Proving these three
statements would suffice for this application. Full linear theory in
(3.10), including variable initial trace and the intrinsic higher norms,
requires additional results.

The following steps establish the reduction without assuming norm density
of smooth functions in the ordinary Hölder space.

* [Extension](../../../LeanGeometry/Analysis/PDE/ParabolicExtension.lean)
  preserves bounds on arbitrary subsets in the parabolic distance. The
  [smooth convolution](../../../LeanGeometry/Analysis/PDE/ParabolicMollifier.lean)
  uses nonnegative kernels with unit integral. Thus the
  [local construction](../../../LeanGeometry/KahlerRicciFlow/AtlasMollifier.lean)
  also works at the two time faces. A [fixed partition](../../../LeanGeometry/KahlerRicciFlow/AtlasPartition.lean)
  and [compact overlap estimate](../../../LeanGeometry/KahlerRicciFlow/ChartPatch.lean)
  yield [global approximations](../../../LeanGeometry/KahlerRicciFlow/ForcingApproximation.lean)
  smooth on the whole space-time product. They converge uniformly with one
  bound in the original graph.
* [Interpolation](../../../LeanGeometry/Analysis/PDE/HolderLimit.lean)
  uses the squared lower weight, including zero weights. The differences
  converge at half the exponent. The lower estimate makes the solutions
  Cauchy in the complete lower graph. [Restoration](../../../LeanGeometry/KahlerRicciFlow/PotentialExponent.lean)
  passes the upper bound to each quotient of the limiting time derivative
  and Levi entries by pointwise convergence. The graph still uses the same
  underlying solution and its actual derivatives.
  [HeatApproximation](../../../LeanGeometry/KahlerRicciFlow/HeatApproximation.lean)
  passes the heat equation at every chart point and returns to the
  original exponent. The three premises can now be obtained from autonomous
  solvability as described below.
* [TimeBootstrap](../../../LeanGeometry/Analysis/PDE/TimeBootstrap.lean)
  differentiates the time integral in space and obtains mixed regularity
  by induction. [HeatRegularity](../../../LeanGeometry/KahlerRicciFlow/HeatRegularity.lean)
  specializes to the determinant ratio in (3.6). The variation has the
  negative trial residual as its additive term. The [client](../../../test/LeanGeometryTests/HeatRegularity.lean)
  uses the actual interiors of the covering sets. The resulting joint
  smoothness is within a closed slab. Spatial smoothness with jointly
  continuous spatial jets of every order still needs to be derived from
  the low-order solution. The extension step is proved below.

### Time-dependent coefficients and initial smooth extension

The [combined client](../../../test/LeanGeometryTests/HeatConstruction.lean)
applies the following chain to the same trial as (3.6)–(3.10) of
[Tosatti v5](https://arxiv.org/pdf/1508.04823v5#page=14).

* [HeatMaximum](../../../LeanGeometry/KahlerRicciFlow/HeatMaximum.lean)
  proves the estimate by time times the forcing supremum and uniqueness
  on each initial segment. If a correction solves the homogeneous
  equation there, its spatial slices vanish and it contributes zero
  under every choice of principal matrix, including at the interface.
* [HeatSlices](../../../LeanGeometry/KahlerRicciFlow/HeatSlices.lean) and
  [HeatOperators](../../../LeanGeometry/KahlerRicciFlow/HeatOperators.lean)
  clamp the metric to the endpoints a and b. Interpolation gives
  continuity of the coefficients in the Hölder graph. The trace of the
  Levi matrix descends on overlaps in operator norm by
  [HolderTrace](../../../LeanGeometry/Analysis/PDE/HolderTrace.lean).
  [TimeGluing](../../../LeanGeometry/Analysis/PDE/TimeGluing.lean)
  uses openness of invertibility near each diagonal pair and causality of
  the corrections. The attainable endpoints form a nonempty open and
  closed set.
* [HeatFreezing](../../../LeanGeometry/KahlerRicciFlow/HeatFreezing.lean)
  assumes surjectivity at each autonomous slice for arbitrary graph
  forcing, with no assumed constants. [HeatBounds](../../../LeanGeometry/KahlerRicciFlow/HeatBounds.lean)
  derives the bounded inverse estimate for solutions and differences.
  The [approximation client](../../../test/LeanGeometryTests/HeatBounds.lean)
  uses both exponents and includes all ambient smooth sources.
  [HeatConstruction](../../../LeanGeometry/KahlerRicciFlow/HeatConstruction.lean)
  needs only one exponent. The trial precedes the choice of exponent,
  while the resulting perturbation and existence time may depend on it.
* [TimeJetExtension](../../../LeanGeometry/Analysis/PDE/TimeJetExtension.lean)
  realizes all normal jets simultaneously on a compact spatial set.
  [InitialTimeExtension](../../../LeanGeometry/Analysis/PDE/InitialTimeExtension.lean)
  recovers mixed derivatives and uses [SmoothPasting](../../../LeanGeometry/Analysis/PDE/SmoothPasting.lean)
  to produce an ambient smooth extension near the initial face.
  [HeatExtension](../../../LeanGeometry/KahlerRicciFlow/HeatExtension.lean)
  applies this on the covering charts after the time bootstrap.
* [MovingRestriction](../../../LeanGeometry/Analysis/PDE/MovingRestriction.lean)
  and [HeatRestriction](../../../LeanGeometry/KahlerRicciFlow/HeatRestriction.lean)
  yield continuity of admissible translated restrictions of individual
  chart fields in operator norm at half the exponent. The
  [client](../../../test/LeanGeometryTests/HeatRestriction.lean) reads
  both components of the actual Levi entries. The
  [translation criterion](../../../LeanGeometry/Analysis/PDE/TranslationJets.lean)
  uses uniqueness in a smooth implicit equation to identify a continuous
  branch. The [trial application](../../../test/LeanGeometryTests/HeatTranslations.lean)
  uses the heat isomorphism and the relative derivative bound strictly
  below one to recover spatial jets, hence the unique flow.

Two calls are missing in this route. Prove autonomous solvability on
the actual finite atlas, with spatially varying coefficients. Then
construct the transformed nonlinear equation, the continuous translated
branch with evaluations uniform in time, and the small derivative error.
Continuity of translated Levi entries alone does not do this. The graph
controls bounded continuous real spatial derivatives through order two,
Hölder Levi entries and the Hölder time derivative. Equivalence to the
transported norm in (3.7), the higher orders and general initial trace in
(3.10) would be additional results. The full theorem remains partial.

### First derivatives in Theorem 3.11

The reference is [Tosatti v5, p. 23](https://arxiv.org/pdf/1508.04823v5#page=23)
and [Sherman–Weinkove v1, §2, (2.1)–(2.9)](https://arxiv.org/pdf/1107.1853v1#page=3).
For a global flow on a compact manifold and comparison on an open set,
[CalabiDerivative](../../../LeanGeometry/KahlerRicciFlow/CalabiDerivative.lean)
controls the squared first real coordinate derivative by a constant times
`1 + S`, where `S` is the squared norm of the difference of connections.
[CalabiCutoff](../../../LeanGeometry/KahlerRicciFlow/CalabiCutoff.lean)
constructs a cutoff, controls its gradient and Laplacian, proves the
square rule and absorbs the mixed term. At each positive-time interior
point the cutoff argument uses a **common** real Y with
`|∂S|² ≤ 2(1 + S)Y` and `(∂t − Δ)S ≤ A(1 + S) − Y`, for a fixed
uniform A. This pair is a sufficient input for the present argument with
a general background. It is not a claimed proof of the flat-background
evolution identity (2.5).

[CalabiLocal](../../../LeanGeometry/KahlerRicciFlow/CalabiLocal.lean)
uses the weights 1 and `t/(1+t)` in the localized maximum argument.
The delayed bound is chosen before the initial metric, and the
initial-data-dependent bound before the flow and the terminal time.
The [normalized midpoint client](../../../test/LeanGeometryTests/CalabiCutoff.lean)
uses the estimates on unit slabs. Neither a cutoff nor a bound for S
is supplied to this last result. The common gradient estimate can now be derived as follows.

[ChernFrame](../../../LeanGeometry/KahlerRicciFlow/ChernFrame.lean)
uses the negative of the Chern connection for the linear part of the frame.
The three-slot pullback preserves the contraction. The two results of
[KatoFrame](../../../LeanGeometry/KahlerRicciFlow/KatoFrame.lean)
allow the metric to be frozen at first order. The
[directional square inequality](../../../LeanGeometry/KahlerRicciFlow/KatoDirection.lean)
then applies, even when the tensor vanishes. For any factorization of the
inverse metric as P times its adjoint, [KatoGradient](../../../LeanGeometry/KahlerRicciFlow/KatoGradient.lean)
pairs the columns of P with their rotations by the imaginary unit. The
quarter in the complex gradient formula and the half in the definition of
Y give the [unconditional bound](../../../LeanGeometry/KahlerRicciFlow/CalabiKato.lean)
`|∂S|² ≤ 2 S Y`. The dissipation Y is half the sum of the squared real
directional derivatives in that moving frame.

[CalabiConnection](../../../LeanGeometry/KahlerRicciFlow/CalabiConnection.lean)
identifies the two Wirtinger terms for the actual connection difference.
The derivative commutes with lowering the output index in the centered
frame. The sum of the two squared norms equals Y.
[CalabiFactor](../../../LeanGeometry/KahlerRicciFlow/CalabiFactor.lean)
proves independence from the choice of inverse-metric factor.
[CalabiCurvature](../../../LeanGeometry/KahlerRicciFlow/CalabiCurvature.lean)
proves holomorphicity of the frame and recovers the antiholomorphic
derivative as the background curvature minus the current curvature.
For a flat reference the resulting sign agrees with the norm in
[Sherman–Weinkove (3.8)](https://arxiv.org/pdf/1107.1853v1#page=5).

[Phong–Sesum–Sturm v2, pp. 9–10, (2.43)–(2.52)](https://arxiv.org/pdf/math/0611794v2#page=9)
is the reference for the next step. Their normalized equation has an
extra scalar term. The following calculations use the unnormalized
equation (1.1) of the lecture.

[CalabiTime](../../../LeanGeometry/KahlerRicciFlow/CalabiTime.lean)
commutes one spatial derivative with the time derivative, differentiates
the actual connection difference and obtains all five product terms for
the time derivative of S. [CalabiLaplacian](../../../LeanGeometry/KahlerRicciFlow/CalabiLaplacian.lean)
writes the spatial Laplacian with the same column directions as the
gradient. [CalabiPair](../../../LeanGeometry/KahlerRicciFlow/CalabiPair.lean)
proves smooth dependence of the pairing on the metric. The
[second derivative rule](../../../LeanGeometry/Analysis/PDE/FlatJetHessian.lean)
keeps the second metric derivative even in a frame with zero first
variation. In [CalabiSpace](../../../LeanGeometry/KahlerRicciFlow/CalabiSpace.lean)
these give an equality for the heat operator on S. Its negative term
is exactly Y. The [client](../../../test/LeanGeometryTests/CalabiSpace.lean)
checks that an upper bound for the other terms suffices for both
inequalities.

[FrameHessian](../../../LeanGeometry/Geometry/Complex/FrameHessian.lean)
expresses the paired real Hessians as a mixed Wirtinger contraction
for any complex normed target. Applying it to the centered metric in
[CalabiMetric](../../../LeanGeometry/KahlerRicciFlow/CalabiMetric.lean)
gives the negative of the Ricci matrix. This is the time derivative of
the metric. [CalabiTensor](../../../LeanGeometry/KahlerRicciFlow/CalabiTensor.lean)
preserves the term from lowering the output of the connection difference.
The second derivative of the centered metric multiplies the undifferentiated
connection difference even at the center. [CalabiVariation](../../../LeanGeometry/KahlerRicciFlow/CalabiVariation.lean)
computes the corresponding metric variation of the pairing.

[CalabiCancellation](../../../LeanGeometry/KahlerRicciFlow/CalabiCancellation.lean)
proves that all three metric variations cancel. Write D for the connection
difference. Let E be its time derivative in the original chart minus
the contracted component Hessian in the centered frame. The resulting
pointwise identity for the unnormalized flow is

`(∂t − Δ)S = Re(⟨D,E⟩ + ⟨E,D⟩) − Y ≤ S + |E|² − Y.`

The [client](../../../test/LeanGeometryTests/CalabiCancellation.lean)
uses the same dissipation in the gradient and heat estimates.
[ChernDerivative](../../../LeanGeometry/Geometry/Kahler/ChernDerivative.lean)
accounts for the two endomorphism slots and the holomorphic covariant
slot of the curvature. [ChernBianchi](../../../LeanGeometry/Geometry/Kahler/ChernBianchi.lean)
differentiates the pure-type curvature identity. The
[contracted identity](../../../LeanGeometry/Geometry/Kahler/ContractedBianchi.lean)
uses the derivative of the inverse metric when differentiating the Ricci
contraction. The [frame Hessian calculation](../../../LeanGeometry/KahlerRicciFlow/CalabiMixed.lean)
holds the center fixed during both differentiations.
[CalabiBackground](../../../LeanGeometry/KahlerRicciFlow/CalabiBackground.lean)
cancels the evolving curvature derivative. In these conventions E is
minus B, where B is the evolving inverse metric contracted with the
evolving covariant derivative of the fixed background curvature.

[ChartInverseBound](../../../LeanGeometry/KahlerRicciFlow/ChartInverseBound.lean)
bounds inverse components by testing the lower comparison on normalized
inverse columns. The [algebraic estimate](../../../LeanGeometry/KahlerRicciFlow/CurvatureContractionBound.lean)
controls the correction terms linear in the connection difference.
[CalabiBackgroundBound](../../../LeanGeometry/KahlerRicciFlow/CalabiBackgroundBound.lean)
chooses A before the varying metric and point on a compact subchart
and gives `|B|² ≤ A(1 + S)`.

[CalabiUniform](../../../LeanGeometry/KahlerRicciFlow/CalabiUniform.lean)
takes a finite cover and uses the same Y for the gradient and heat bounds.
It applies [the cutoff estimate](../../../LeanGeometry/KahlerRicciFlow/CalabiCutoff.lean#L230)
directly with this evolution inequality. The resulting comparison estimate
needs no separate heat inequality. [CalabiFirst](../../../LeanGeometry/KahlerRicciFlow/CalabiFirst.lean#L31)
gives the related bound under an explicit heat inequality. The
[client](../../../test/LeanGeometryTests/CalabiUniform.lean) works for
every finite or infinite endpoint. Comparison only on the given open set
suffices for global flows on compact X. The delayed bound is chosen before
the initial metric. For the full statement on p. 23, the flow itself must
be allowed to exist only on the open set. [CalabiIntrinsic](../../../LeanGeometry/KahlerRicciFlow/CalabiIntrinsic.lean)
bounds the first Hermitian norm on each compact subset. Its frame formula
sums the Hilbert–Schmidt norm of the metric and the square root of twice
the squared norm of its holomorphic background covariant derivative.
The conjugate derivative is the adjoint. The time weight is t/(1+t).
The [client](../../../test/LeanGeometryTests/CalabiIntrinsic.lean)
retains the delayed constant before the choice of initial metric. The
real Levi-Civita norm convention and orders two and higher remain open.

## 3. The limiting potential and positivity at the terminal time in Section 3.4

Following the notes, assume for contradiction that $0\lt T_{\max}\lt T_{\rm class}$. First choose $S\gt T_{\max}$, the background slope, a positive volume form and an error constant $A$. Only then apply the speed bound for the potential to each solution. Using [compactness at the terminal time](../../../LeanGeometry/KahlerRicciFlow/TerminalJets.lean), the [terminal time theorem](../../../LeanGeometry/KahlerRicciFlow/TerminalMetric.lean#L65) proves that if spatial derivatives of every positive order are eventually bounded on compact subsets of each chart, there is a unique smooth limiting potential. The zeroth-order error is at most $A(T_{\max}-t)$, and spatial derivatives of every order converge uniformly on compact subsets of charts. The Hessian limit and the two-sided comparison of Corollary 3.10 imply positive definiteness of the terminal metric. For the metric itself the direct conclusion is pointwise convergence. The [full type](../../../test/LeanGeometryTests/Kahler/Lecture/Checks/TerminalMetric.lean) includes the positive-order derivative bounds as an additional input.

This step does not derive the estimates on the entire time interval with the precise dependence of constants required by Theorem 3.6. General short-time existence, matching time derivatives on both sides of the terminal time and smooth continuation remain gaps in Theorem 3.1.

## 4. Convergence in Section 5

[Page 38 of the notes](https://arxiv.org/pdf/1508.04823v5#page=38) first fixes a solution for all time. For negative first Chern class, [compactness of closed forms](../../../LeanGeometry/Geometry/Complex/ClosedFormCompactness.lean) and [identification of the limit](../../../LeanGeometry/KahlerRicciFlow/FlowCompactness.lean) reduce convergence and uniqueness in Theorem 5.2 to local derivative bounds of all orders and also prove the converse implication. The required compactness follows from the local derivative bounds without assuming a candidate limit or a convergent subsequence.

[Time rescaling](../../../LeanGeometry/KahlerRicciFlow/TimeSlab.lean#L88-L132) gives the same two-sided comparison on every unit interval and bounds the zeroth-order coordinate norms. The [midpoint reduction](../../../LeanGeometry/KahlerRicciFlow/Midpoint.lean#L19-L28) requires a bound for each positive derivative order at time 1/2, uniform in the initial metric of the unnormalized flow.

For order one, the [unit-interval client](../../../test/LeanGeometryTests/CalabiUniform.lean#L62-L82) applies [the comparison estimate](../../../LeanGeometry/KahlerRicciFlow/CalabiUniform.lean#L84-L96) with $U=X$ and delay $1/2$. It fixes $C(1/2)$ before choosing the initial metric and flow. The flow supplies positivity at time zero. The [full convergence argument](../../../test/LeanGeometryTests/Kahler/Integration/Checks/Midpoint.lean) still needs orders two and higher, as in [the estimates after (5.8)](https://arxiv.org/pdf/1508.04823v5#page=41). Constructing an all-time solution from arbitrary initial data also requires Theorem 3.1.

## 5. Review record

### Library revision for the research branch

The independent reviewer `release_audit` recorded expectations from
[Tosatti v5](https://arxiv.org/pdf/1508.04823v5#page=14) before inspecting
this revision. The review covered the scope of the short-time reduction
and the local derivative estimate, the Calabi clients, registration of
72 new test modules and the 183 public targets in the ledger. The reviewer
confirmed the conditional scope of the reduction and first-order control
for global flows with local comparison. The full local theorem and the
unconditional short-time theorem remain pending **in this library**.
This was a targeted source review. Full author confirmation remains pending.

The 155 changed Lean files, including the two import files, have aggregate
SHA-256 `343377622fbe541ab040f5a1804e1f1a4b806b0a3951501a327f9231d682bcd3`.
Run the following at [the reviewed revision](https://github.com/FilSid/LeanGeometry/tree/e2b2194c6eaf4e225011b8ecdb178a899161a535) to reproduce the digest.

```sh
git diff --name-only 9e547bf38b6d9bc983cf9afde51b6927f2e76054 HEAD -- LeanGeometry test |
  grep '\.lean$' | LC_ALL=C sort | xargs shasum -a 256 | shasum -a 256
```

The lecture and integration audits both reach `ChartNorm`. The checker
requires the two inventories, axiom sets and direct edges of shared modules
to agree before counting each shared module once.

### Autonomous reduction, extension and Hermitian first-order bound

The independent source reviewer `review_heat` started in a fresh context.
The reviewer first recorded the full initial trace and arbitrary right-hand
side of (3.9)–(3.10), the time and metric dependencies of Theorem 3.11,
and the local estimates of [Sherman–Weinkove v1](https://arxiv.org/pdf/1107.1853v1#page=3).
The reviewer compared these with the proofs and actual clients before
reading earlier assessments and did no proof, integration or repair work.

Verdict for the revisions below was positive for the intermediate
statements, with both numbered claims pending. The review confirmed the
interface argument, choice of one exponent for the trial, ambient germs
and the Hermitian contraction in a background unitary frame. It identified
the distinction between the trial data and the exponent-dependent solution.
The updated test comment and the later translation and implicit-equation
clients were reviewed again. No author confirmation or upstream CI is
claimed. This review concerns the hypotheses and conclusions. Compilation
and axiom checks are separate. The remaining mathematical obligations
are listed above and in the progress table.

The SHA-256 of the 34 lines with full file hashes and repository paths
in path order is `30ddd74a8c3e10caf4090a3a25b60c0c1427dab7cd0934a390cb3a3949df22a8`.
The format is the output of `shasum -a 256` sorted by `LC_ALL=C sort -k2`.

| File | SHA-256 prefix |
| --- | --- |
| [LeanGeometry/Analysis/PDE/HolderTrace.lean](../../../LeanGeometry/Analysis/PDE/HolderTrace.lean) | `8dc02b81616cb048` |
| [LeanGeometry/Analysis/PDE/InitialTimeExtension.lean](../../../LeanGeometry/Analysis/PDE/InitialTimeExtension.lean) | `628ede54dce2ac41` |
| [LeanGeometry/Analysis/PDE/MovingRestriction.lean](../../../LeanGeometry/Analysis/PDE/MovingRestriction.lean) | `06f942b51a3a2cdd` |
| [LeanGeometry/Analysis/PDE/SmoothPasting.lean](../../../LeanGeometry/Analysis/PDE/SmoothPasting.lean) | `06dd234e77c66752` |
| [LeanGeometry/Analysis/PDE/TimeGluing.lean](../../../LeanGeometry/Analysis/PDE/TimeGluing.lean) | `4cab5cdaa80e7d29` |
| [LeanGeometry/Analysis/PDE/TimeJetExtension.lean](../../../LeanGeometry/Analysis/PDE/TimeJetExtension.lean) | `939cdb7bb3113d95` |
| [LeanGeometry/Analysis/PDE/TranslationJets.lean](../../../LeanGeometry/Analysis/PDE/TranslationJets.lean) | `ab27b24fbb5c5bbe` |
| [LeanGeometry/KahlerRicciFlow/CalabiIntrinsic.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiIntrinsic.lean) | `3de327487438f859` |
| [LeanGeometry/KahlerRicciFlow/HeatBounds.lean](../../../LeanGeometry/KahlerRicciFlow/HeatBounds.lean) | `2b94f60d1c4b4b75` |
| [LeanGeometry/KahlerRicciFlow/HeatConstruction.lean](../../../LeanGeometry/KahlerRicciFlow/HeatConstruction.lean) | `8ed10dc325a307b5` |
| [LeanGeometry/KahlerRicciFlow/HeatExtension.lean](../../../LeanGeometry/KahlerRicciFlow/HeatExtension.lean) | `f0e6a1d311911cad` |
| [LeanGeometry/KahlerRicciFlow/HeatFreezing.lean](../../../LeanGeometry/KahlerRicciFlow/HeatFreezing.lean) | `9d8b71b0bc6ca325` |
| [LeanGeometry/KahlerRicciFlow/HeatMaximum.lean](../../../LeanGeometry/KahlerRicciFlow/HeatMaximum.lean) | `d15842a8fc40d468` |
| [LeanGeometry/KahlerRicciFlow/HeatOperators.lean](../../../LeanGeometry/KahlerRicciFlow/HeatOperators.lean) | `d91136e5d76538f1` |
| [LeanGeometry/KahlerRicciFlow/HeatRestriction.lean](../../../LeanGeometry/KahlerRicciFlow/HeatRestriction.lean) | `ec25c3c66694f41f` |
| [LeanGeometry/KahlerRicciFlow/HeatSlices.lean](../../../LeanGeometry/KahlerRicciFlow/HeatSlices.lean) | `46de87b3642e445c` |
| [LeanGeometry/KahlerRicciFlow/HeatTranslations.lean](../../../LeanGeometry/KahlerRicciFlow/HeatTranslations.lean) | `03980ab9940b7491` |
| [test/LeanGeometryTests/CalabiIntrinsic.lean](../../../test/LeanGeometryTests/CalabiIntrinsic.lean) | `e46a46d5b1d59479` |
| [test/LeanGeometryTests/HeatBounds.lean](../../../test/LeanGeometryTests/HeatBounds.lean) | `1956013f16849cfa` |
| [test/LeanGeometryTests/HeatConstruction.lean](../../../test/LeanGeometryTests/HeatConstruction.lean) | `6582f577e3054f2a` |
| [test/LeanGeometryTests/HeatExtension.lean](../../../test/LeanGeometryTests/HeatExtension.lean) | `f08e260ea41c3da3` |
| [test/LeanGeometryTests/HeatFreezing.lean](../../../test/LeanGeometryTests/HeatFreezing.lean) | `305d68209ecf0f43` |
| [test/LeanGeometryTests/HeatMaximum.lean](../../../test/LeanGeometryTests/HeatMaximum.lean) | `49dfd194616f5400` |
| [test/LeanGeometryTests/HeatOperators.lean](../../../test/LeanGeometryTests/HeatOperators.lean) | `3cd06099de5a77ab` |
| [test/LeanGeometryTests/HeatRestriction.lean](../../../test/LeanGeometryTests/HeatRestriction.lean) | `4a2cadc6d32f4696` |
| [test/LeanGeometryTests/HeatSlices.lean](../../../test/LeanGeometryTests/HeatSlices.lean) | `c18175f5b552fb4d` |
| [test/LeanGeometryTests/HeatTranslations.lean](../../../test/LeanGeometryTests/HeatTranslations.lean) | `f862e36c9f3195e9` |
| [test/LeanGeometryTests/HolderTrace.lean](../../../test/LeanGeometryTests/HolderTrace.lean) | `7227070833deed1c` |
| [test/LeanGeometryTests/InitialTimeExtension.lean](../../../test/LeanGeometryTests/InitialTimeExtension.lean) | `c105ae35ae582b0c` |
| [test/LeanGeometryTests/MovingRestriction.lean](../../../test/LeanGeometryTests/MovingRestriction.lean) | `a1d767a9d8d03f9a` |
| [test/LeanGeometryTests/SmoothPasting.lean](../../../test/LeanGeometryTests/SmoothPasting.lean) | `b3ad831f73b3746a` |
| [test/LeanGeometryTests/TimeGluing.lean](../../../test/LeanGeometryTests/TimeGluing.lean) | `055d4ea7d2cd03c0` |
| [test/LeanGeometryTests/TimeJetExtension.lean](../../../test/LeanGeometryTests/TimeJetExtension.lean) | `05e8f18fc180c9c9` |
| [test/LeanGeometryTests/TranslationJets.lean](../../../test/LeanGeometryTests/TranslationJets.lean) | `b14f8387d05a774f` |

### Local follow-up on the parabolic estimates

Based on `9e547bf38b6d9bc983cf9afde51b6927f2e76054` plus the file versions
below. The independent source reviewer `source_audit` recorded expectations
from Tosatti v5 and Sherman–Weinkove v1 before inspecting the candidates.
The criteria were a common positive time and one witness for the residual,
trace and positivity, endpoint regularity, and the order of all constant
choices in 3.11. The reviewer inspected the statements, definitions,
proofs and use sites in successive batches, without writing the proofs.
The conditional results match those scopes. The initial derivative and
the derivative of the combined potential, originally absent in the
increment argument, were verified separately in ForcingTime and TrialHeat.
On reopening the short-time review the reviewer confirmed the order of
the choices before the exponent and the specialization to the zero trace
graph in HeatDomain. Review of HeatRecovery confirmed the determinant
normalization, the common variation, the right derivative at zero and
the original metric on the interval of length T/c.
The reviewer checked both directional weights and
the finite restriction argument for infinite endpoints. A follow-up
confirmed the two covariant norms, factor independence and the sign of
the curvature term. Against Phong–Sesum–Sturm v2, the reviewer
separately checked the five time variations, the second metric term
in the Hessian, the sign of the heat operator and the single copy of Y.
On further review of the centered frame calculation, the reviewer
confirmed the mixed Hessian normalization, the negative Ricci contraction,
both terms after lowering the connection, cancellation of the three
metric variations and the bound by S plus the squared norm of E minus Y.
The separate bound for E was still a hypothesis in that earlier client.

The independent source reviewer `independent_bianchi` recorded E1 before
seeing the nine modules from ChernDerivative through CalabiUniform and
their tests, and E2 before seeing the eleven modules on approximation and
regularity and their tests. Both reviews apply to the source and test
hashes listed below. The reviewer took no part in the proofs, integration
or repairs.

* E1 compared the curvature conventions with [Phong–Sesum–Sturm v2,
  pp. 9–10](https://arxiv.org/pdf/math/0611794v2#page=9) and the scope
  with Tosatti and Sherman–Weinkove. It confirmed the slot corrections,
  contraction, fixed center, sign E = −B, constant order, and use of a
  common dissipation in the first derivative estimate. An intermediate
  expression between (2.43) and (2.44) of the reference has a sign or
  index discrepancy. The computation uses (2.24) and agrees with (2.50).
  This observation concerns that reference, with no new erratum asserted
  for KAWA.
* E2 compared (3.6)–(3.11) with the large Hölder approximation and the
  time regularity argument. It confirmed the overlap bounds, retention of
  the common limit and endpoint conditions, the trial metric in the
  combined call, and the negative residual in the evolution of the
  variation. The two Schauder estimates and smooth solver are hypotheses.
  The identification of the full intrinsic norm, the spatial bootstrap
  and the initial extension are outside this verdict.
The restrictions above prevent acceptance as either
full source theorem.
This working-tree review does not include author confirmation, upstream
CI or a release decision. The claims remain unfrozen.

SHA-256 prefixes identify the reviewed sources and tests. The subsequent
historical records retain their own scope.

| File | SHA-256 prefix |
| --- | --- |
| [LeanGeometry/Analysis/PDE/FlatJetHessian.lean](../../../LeanGeometry/Analysis/PDE/FlatJetHessian.lean) | `dd33f57670576246` |
| [LeanGeometry/Analysis/PDE/HolderDescent.lean](../../../LeanGeometry/Analysis/PDE/HolderDescent.lean) | `68e87e09871e1021` |
| [LeanGeometry/Analysis/PDE/HolderDet.lean](../../../LeanGeometry/Analysis/PDE/HolderDet.lean) | `9d97f9a913574035` |
| [LeanGeometry/Analysis/PDE/HolderGraph.lean](../../../LeanGeometry/Analysis/PDE/HolderGraph.lean) | `098df8de86cf4fb7` |
| [LeanGeometry/Analysis/PDE/HolderLimit.lean](../../../LeanGeometry/Analysis/PDE/HolderLimit.lean) | `3264888fb3f66066` |
| [LeanGeometry/Analysis/PDE/HolderLog.lean](../../../LeanGeometry/Analysis/PDE/HolderLog.lean) | `473000ff66c4e666` |
| [LeanGeometry/Analysis/PDE/ParabolicExtension.lean](../../../LeanGeometry/Analysis/PDE/ParabolicExtension.lean) | `203e1eced1c00b8d` |
| [LeanGeometry/Analysis/PDE/ParabolicMollifier.lean](../../../LeanGeometry/Analysis/PDE/ParabolicMollifier.lean) | `94ad940304f7d9bc` |
| [LeanGeometry/Analysis/PDE/TimeBootstrap.lean](../../../LeanGeometry/Analysis/PDE/TimeBootstrap.lean) | `2417e4e4938de0aa` |
| [LeanGeometry/Analysis/PDE/UniformSpatialJets.lean](../../../LeanGeometry/Analysis/PDE/UniformSpatialJets.lean) | `90759c6491e9869f` |
| [LeanGeometry/Geometry/Complex/FrameHessian.lean](../../../LeanGeometry/Geometry/Complex/FrameHessian.lean) | `b3b62ab3fcd6778c` |
| [LeanGeometry/Geometry/Kahler/ChernBianchi.lean](../../../LeanGeometry/Geometry/Kahler/ChernBianchi.lean) | `c4eceab78a02d6fd` |
| [LeanGeometry/Geometry/Kahler/ChernDerivative.lean](../../../LeanGeometry/Geometry/Kahler/ChernDerivative.lean) | `557075d5494f28cd` |
| [LeanGeometry/Geometry/Kahler/ContractedBianchi.lean](../../../LeanGeometry/Geometry/Kahler/ContractedBianchi.lean) | `23187959f42367b5` |
| [LeanGeometry/KahlerRicciFlow/AtlasMollifier.lean](../../../LeanGeometry/KahlerRicciFlow/AtlasMollifier.lean) | `fc20ea161d8b26b3` |
| [LeanGeometry/KahlerRicciFlow/AtlasPartition.lean](../../../LeanGeometry/KahlerRicciFlow/AtlasPartition.lean) | `f2e49e06af447383` |
| [LeanGeometry/KahlerRicciFlow/AtlasRegularity.lean](../../../LeanGeometry/KahlerRicciFlow/AtlasRegularity.lean) | `087730125d7db938` |
| [LeanGeometry/KahlerRicciFlow/CalabiBackground.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiBackground.lean) | `eb3eaa5e70c7ff3d` |
| [LeanGeometry/KahlerRicciFlow/CalabiBackgroundBound.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiBackgroundBound.lean) | `91c62ee8011ce37f` |
| [LeanGeometry/KahlerRicciFlow/CalabiCancellation.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiCancellation.lean) | `ef481bd25133cc66` |
| [LeanGeometry/KahlerRicciFlow/CalabiConnection.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiConnection.lean) | `fc0bb6041c4ad876` |
| [LeanGeometry/KahlerRicciFlow/CalabiCurvature.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiCurvature.lean) | `01b62294c17f9350` |
| [LeanGeometry/KahlerRicciFlow/CalabiCutoff.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiCutoff.lean) | `90b7caad07fada1e` |
| [LeanGeometry/KahlerRicciFlow/CalabiDerivative.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiDerivative.lean) | `eb59d3cc01065899` |
| [LeanGeometry/KahlerRicciFlow/CalabiFactor.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiFactor.lean) | `2d4643d2264f4e8e` |
| [LeanGeometry/KahlerRicciFlow/CalabiFirst.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiFirst.lean) | `9ce462dcc55320c4` |
| [LeanGeometry/KahlerRicciFlow/CalabiKato.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiKato.lean) | `cca0703ea4b4bef1` |
| [LeanGeometry/KahlerRicciFlow/CalabiLaplacian.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiLaplacian.lean) | `13772bb405964249` |
| [LeanGeometry/KahlerRicciFlow/CalabiLocal.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiLocal.lean) | `09defd0e6bbe7926` |
| [LeanGeometry/KahlerRicciFlow/CalabiMetric.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiMetric.lean) | `96d7dcb5610fc30e` |
| [LeanGeometry/KahlerRicciFlow/CalabiMixed.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiMixed.lean) | `1fa98d4c618b73c9` |
| [LeanGeometry/KahlerRicciFlow/CalabiPair.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiPair.lean) | `bf6a9e4d5256d3fb` |
| [LeanGeometry/KahlerRicciFlow/CalabiSpace.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiSpace.lean) | `8908b562dd4c864c` |
| [LeanGeometry/KahlerRicciFlow/CalabiTensor.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiTensor.lean) | `2da62a03ee67e7da` |
| [LeanGeometry/KahlerRicciFlow/CalabiTime.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiTime.lean) | `221c710f6bcf2c86` |
| [LeanGeometry/KahlerRicciFlow/CalabiUniform.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiUniform.lean) | `d85e67a2d343d47f` |
| [LeanGeometry/KahlerRicciFlow/CalabiVariation.lean](../../../LeanGeometry/KahlerRicciFlow/CalabiVariation.lean) | `d198284484a18b2a` |
| [LeanGeometry/KahlerRicciFlow/ChartForcing.lean](../../../LeanGeometry/KahlerRicciFlow/ChartForcing.lean) | `44a649692baded83` |
| [LeanGeometry/KahlerRicciFlow/ChartInverseBound.lean](../../../LeanGeometry/KahlerRicciFlow/ChartInverseBound.lean) | `d45526a6614b3a9b` |
| [LeanGeometry/KahlerRicciFlow/ChartPatch.lean](../../../LeanGeometry/KahlerRicciFlow/ChartPatch.lean) | `7913948293755298` |
| [LeanGeometry/KahlerRicciFlow/ChernFrame.lean](../../../LeanGeometry/KahlerRicciFlow/ChernFrame.lean) | `2ecebd12888749e2` |
| [LeanGeometry/KahlerRicciFlow/CurvatureContractionBound.lean](../../../LeanGeometry/KahlerRicciFlow/CurvatureContractionBound.lean) | `d640cb5005dc576e` |
| [LeanGeometry/KahlerRicciFlow/DomainRealization.lean](../../../LeanGeometry/KahlerRicciFlow/DomainRealization.lean) | `ab42530b3f384000` |
| [LeanGeometry/KahlerRicciFlow/ForcingApproximation.lean](../../../LeanGeometry/KahlerRicciFlow/ForcingApproximation.lean) | `cab0e2af115a6d91` |
| [LeanGeometry/KahlerRicciFlow/ForcingTime.lean](../../../LeanGeometry/KahlerRicciFlow/ForcingTime.lean) | `98ddd17f63a39f4f` |
| [LeanGeometry/KahlerRicciFlow/HeatApproximation.lean](../../../LeanGeometry/KahlerRicciFlow/HeatApproximation.lean) | `a09cf5a0dc0c1995` |
| [LeanGeometry/KahlerRicciFlow/HeatChart.lean](../../../LeanGeometry/KahlerRicciFlow/HeatChart.lean) | `31373598006ba55d` |
| [LeanGeometry/KahlerRicciFlow/HeatDomain.lean](../../../LeanGeometry/KahlerRicciFlow/HeatDomain.lean) | `3107f4e7486b9a8e` |
| [LeanGeometry/KahlerRicciFlow/HeatLift.lean](../../../LeanGeometry/KahlerRicciFlow/HeatLift.lean) | `6a48cf27c0b6f795` |
| [LeanGeometry/KahlerRicciFlow/HeatPerturbation.lean](../../../LeanGeometry/KahlerRicciFlow/HeatPerturbation.lean) | `62c8350d66d19abf` |
| [LeanGeometry/KahlerRicciFlow/HeatRecovery.lean](../../../LeanGeometry/KahlerRicciFlow/HeatRecovery.lean) | `47003b9d01f7796c` |
| [LeanGeometry/KahlerRicciFlow/HeatRegularity.lean](../../../LeanGeometry/KahlerRicciFlow/HeatRegularity.lean) | `e67217484b42c4c1` |
| [LeanGeometry/KahlerRicciFlow/KatoDirection.lean](../../../LeanGeometry/KahlerRicciFlow/KatoDirection.lean) | `fa2a91516843f3fa` |
| [LeanGeometry/KahlerRicciFlow/KatoFrame.lean](../../../LeanGeometry/KahlerRicciFlow/KatoFrame.lean) | `545a619a4f2a3d1e` |
| [LeanGeometry/KahlerRicciFlow/KatoGradient.lean](../../../LeanGeometry/KahlerRicciFlow/KatoGradient.lean) | `fcbc157068a962b2` |
| [LeanGeometry/KahlerRicciFlow/LinearHeatBound.lean](../../../LeanGeometry/KahlerRicciFlow/LinearHeatBound.lean) | `3f3c8b4ec54737ad` |
| [LeanGeometry/KahlerRicciFlow/MetricLinearization.lean](../../../LeanGeometry/KahlerRicciFlow/MetricLinearization.lean) | `f1a43b55d6d01899` |
| [LeanGeometry/KahlerRicciFlow/MetricPerturbation.lean](../../../LeanGeometry/KahlerRicciFlow/MetricPerturbation.lean) | `e4d1760fcdc05ad2` |
| [LeanGeometry/KahlerRicciFlow/ParabolicLinearization.lean](../../../LeanGeometry/KahlerRicciFlow/ParabolicLinearization.lean) | `40fefdcc4d533891` |
| [LeanGeometry/KahlerRicciFlow/PerturbedPotential.lean](../../../LeanGeometry/KahlerRicciFlow/PerturbedPotential.lean) | `9a73ed49b2553421` |
| [LeanGeometry/KahlerRicciFlow/PotentialDomain.lean](../../../LeanGeometry/KahlerRicciFlow/PotentialDomain.lean) | `022b0b426b02c8ee` |
| [LeanGeometry/KahlerRicciFlow/PotentialExponent.lean](../../../LeanGeometry/KahlerRicciFlow/PotentialExponent.lean) | `72e2bbac13a0a2ec` |
| [LeanGeometry/KahlerRicciFlow/TimeGraph.lean](../../../LeanGeometry/KahlerRicciFlow/TimeGraph.lean) | `215e90733761a7e0` |
| [LeanGeometry/KahlerRicciFlow/TrialHeat.lean](../../../LeanGeometry/KahlerRicciFlow/TrialHeat.lean) | `bba3c805ede97d19` |
| [test/LeanGeometryTests/AtlasMollifier.lean](../../../test/LeanGeometryTests/AtlasMollifier.lean) | `f9aa95d65b3ff089` |
| [test/LeanGeometryTests/AtlasPartition.lean](../../../test/LeanGeometryTests/AtlasPartition.lean) | `2ee5db97680117a0` |
| [test/LeanGeometryTests/AtlasRegularity.lean](../../../test/LeanGeometryTests/AtlasRegularity.lean) | `e8126ac90fdb458d` |
| [test/LeanGeometryTests/CalabiBackground.lean](../../../test/LeanGeometryTests/CalabiBackground.lean) | `9d422cb188e7740e` |
| [test/LeanGeometryTests/CalabiBackgroundBound.lean](../../../test/LeanGeometryTests/CalabiBackgroundBound.lean) | `1565efd4b8716fc2` |
| [test/LeanGeometryTests/CalabiCancellation.lean](../../../test/LeanGeometryTests/CalabiCancellation.lean) | `a9abde53f416c4e5` |
| [test/LeanGeometryTests/CalabiConnection.lean](../../../test/LeanGeometryTests/CalabiConnection.lean) | `7a3a7021e0e201cd` |
| [test/LeanGeometryTests/CalabiCurvature.lean](../../../test/LeanGeometryTests/CalabiCurvature.lean) | `5f125c5dfc4502e4` |
| [test/LeanGeometryTests/CalabiCutoff.lean](../../../test/LeanGeometryTests/CalabiCutoff.lean) | `d8665ada93261271` |
| [test/LeanGeometryTests/CalabiDerivative.lean](../../../test/LeanGeometryTests/CalabiDerivative.lean) | `38f561d60c73f109` |
| [test/LeanGeometryTests/CalabiFactor.lean](../../../test/LeanGeometryTests/CalabiFactor.lean) | `5dd843b2f2182e9b` |
| [test/LeanGeometryTests/CalabiFirst.lean](../../../test/LeanGeometryTests/CalabiFirst.lean) | `871da29c01bc3d45` |
| [test/LeanGeometryTests/CalabiKato.lean](../../../test/LeanGeometryTests/CalabiKato.lean) | `7ece91dacee98e5d` |
| [test/LeanGeometryTests/CalabiLaplacian.lean](../../../test/LeanGeometryTests/CalabiLaplacian.lean) | `7eb4c6ab66bcd56d` |
| [test/LeanGeometryTests/CalabiLocal.lean](../../../test/LeanGeometryTests/CalabiLocal.lean) | `60c22e610cf62784` |
| [test/LeanGeometryTests/CalabiMetric.lean](../../../test/LeanGeometryTests/CalabiMetric.lean) | `79badc59f4c30d5f` |
| [test/LeanGeometryTests/CalabiMixed.lean](../../../test/LeanGeometryTests/CalabiMixed.lean) | `bf6030ae7799b04f` |
| [test/LeanGeometryTests/CalabiPair.lean](../../../test/LeanGeometryTests/CalabiPair.lean) | `acf2ff035679cb43` |
| [test/LeanGeometryTests/CalabiSpace.lean](../../../test/LeanGeometryTests/CalabiSpace.lean) | `d193402e8b253984` |
| [test/LeanGeometryTests/CalabiTensor.lean](../../../test/LeanGeometryTests/CalabiTensor.lean) | `593deddf2136f4d3` |
| [test/LeanGeometryTests/CalabiTime.lean](../../../test/LeanGeometryTests/CalabiTime.lean) | `63f1dc9bbf45fbc5` |
| [test/LeanGeometryTests/CalabiUniform.lean](../../../test/LeanGeometryTests/CalabiUniform.lean) | `552fc138f6e6c80b` |
| [test/LeanGeometryTests/CalabiVariation.lean](../../../test/LeanGeometryTests/CalabiVariation.lean) | `a0b8c5a0bb3de641` |
| [test/LeanGeometryTests/ChartInverseBound.lean](../../../test/LeanGeometryTests/ChartInverseBound.lean) | `1c2dd25955e08307` |
| [test/LeanGeometryTests/ChartPatch.lean](../../../test/LeanGeometryTests/ChartPatch.lean) | `edc777edb467eb6b` |
| [test/LeanGeometryTests/ChernBianchi.lean](../../../test/LeanGeometryTests/ChernBianchi.lean) | `117bb53a18a749e8` |
| [test/LeanGeometryTests/ChernDerivative.lean](../../../test/LeanGeometryTests/ChernDerivative.lean) | `e78bebc9ac7e4468` |
| [test/LeanGeometryTests/ChernFrame.lean](../../../test/LeanGeometryTests/ChernFrame.lean) | `18629c585f72355b` |
| [test/LeanGeometryTests/ContractedBianchi.lean](../../../test/LeanGeometryTests/ContractedBianchi.lean) | `f461e2a8e9e7b170` |
| [test/LeanGeometryTests/CurvatureContractionBound.lean](../../../test/LeanGeometryTests/CurvatureContractionBound.lean) | `b686269591e3104b` |
| [test/LeanGeometryTests/DomainRealization.lean](../../../test/LeanGeometryTests/DomainRealization.lean) | `c3994f03e3f014de` |
| [test/LeanGeometryTests/FlatJetHessian.lean](../../../test/LeanGeometryTests/FlatJetHessian.lean) | `87412a83c1d37ffa` |
| [test/LeanGeometryTests/ForcingApproximation.lean](../../../test/LeanGeometryTests/ForcingApproximation.lean) | `82b6ed5e5715db18` |
| [test/LeanGeometryTests/FrameHessian.lean](../../../test/LeanGeometryTests/FrameHessian.lean) | `c72825746e3ffef3` |
| [test/LeanGeometryTests/HeatApproximation.lean](../../../test/LeanGeometryTests/HeatApproximation.lean) | `e7aa37febb696339` |
| [test/LeanGeometryTests/HeatDomain.lean](../../../test/LeanGeometryTests/HeatDomain.lean) | `b7c8073059d34286` |
| [test/LeanGeometryTests/HeatLift.lean](../../../test/LeanGeometryTests/HeatLift.lean) | `43eeb0a63448b78f` |
| [test/LeanGeometryTests/HeatPerturbation.lean](../../../test/LeanGeometryTests/HeatPerturbation.lean) | `b8362ab3a5070e1f` |
| [test/LeanGeometryTests/HeatRecovery.lean](../../../test/LeanGeometryTests/HeatRecovery.lean) | `501263f51c4583db` |
| [test/LeanGeometryTests/HeatRegularity.lean](../../../test/LeanGeometryTests/HeatRegularity.lean) | `6abb6cdd4d0c0bd3` |
| [test/LeanGeometryTests/HolderLimit.lean](../../../test/LeanGeometryTests/HolderLimit.lean) | `a3b6de26ecae8027` |
| [test/LeanGeometryTests/KatoDirection.lean](../../../test/LeanGeometryTests/KatoDirection.lean) | `80ad033530d93c84` |
| [test/LeanGeometryTests/KatoFrame.lean](../../../test/LeanGeometryTests/KatoFrame.lean) | `1d5306017812b8cb` |
| [test/LeanGeometryTests/KatoGradient.lean](../../../test/LeanGeometryTests/KatoGradient.lean) | `4c2e73828b181450` |
| [test/LeanGeometryTests/MetricPerturbation.lean](../../../test/LeanGeometryTests/MetricPerturbation.lean) | `5c106792a4f01f76` |
| [test/LeanGeometryTests/ParabolicExtension.lean](../../../test/LeanGeometryTests/ParabolicExtension.lean) | `14c1415c6f33b0da` |
| [test/LeanGeometryTests/ParabolicLinearization.lean](../../../test/LeanGeometryTests/ParabolicLinearization.lean) | `74a51a652e1dfa4f` |
| [test/LeanGeometryTests/ParabolicMollifier.lean](../../../test/LeanGeometryTests/ParabolicMollifier.lean) | `e84ddfa9b6ece30e` |
| [test/LeanGeometryTests/PotentialDomain.lean](../../../test/LeanGeometryTests/PotentialDomain.lean) | `968a22cd8b57499a` |
| [test/LeanGeometryTests/PotentialExponent.lean](../../../test/LeanGeometryTests/PotentialExponent.lean) | `108471787d57ae61` |
| [test/LeanGeometryTests/ShortTime.lean](../../../test/LeanGeometryTests/ShortTime.lean) | `20a6313443006feb` |
| [test/LeanGeometryTests/TimeBootstrap.lean](../../../test/LeanGeometryTests/TimeBootstrap.lean) | `fa43d018da103fc6` |
| [test/LeanGeometryTests/TimeGraph.lean](../../../test/LeanGeometryTests/TimeGraph.lean) | `68a91929fa02a72a` |
| [test/LeanGeometryTests/TrialHeat.lean](../../../test/LeanGeometryTests/TrialHeat.lean) | `61116cfd1afd1e2b` |
| [test/LeanGeometryTests/UniformSpatialJets.lean](../../../test/LeanGeometryTests/UniformSpatialJets.lean) | `3aa796bb2e7544ce` |

### Earlier results

The source links above point to current providers. This independent statement review used the first 12 characters of the SHA-256 hashes of four [historical files](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/README.md). The numerical dimension is a different choice of exponent from the one in the notes. The additional positive-order derivative bounds are still to be proved. See the [verification report](Verification.md) for separate results on compilation, axiom traversal and kernel checking.

| File | SHA-256 prefix |
|---|---|
| CanonicalGrowth.lean | 3d2d1eb69374 |
| NumericalDimension.lean | fcaf4d4f0374 |
| TerminalMetric.lean | 09657993fb72 |
| TerminalJets.lean | e417a4f8d8b8 |
