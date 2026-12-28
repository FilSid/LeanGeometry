# Xu–Zhang proof roadmap

## Current task

Resume here after any interruption. Read [AGENTS.md](../../AGENTS.md),
[the research workflow](../../roadmap/agent-workflow.md), the
[exact four targets](Expectations.md) and this section. Check the actual
branch and uncommitted files before touching any draft. The branch is
`feat/xu-zhang-kahler-shrinkers`, with starting base `9e547bf3`.
The [previous results](README.md) and [independent review](Review.md)
cover successive supporting revisions. The initial return point was
`9129b267`. No source claim has passed acceptance.

**Current task C4–6, A4, F16 and B1.** The [dependency table](#dependency-graph-and-outstanding-milestones)
lists the four major open connections for 1.2. A and B remain especially
substantial. Keep C and D moving in parallel with their construction.

* C4 (integrator). For the elliptic step continue the running build of
  `TauCeti.Analysis.Distribution.WaveFrontSet.EllipticRegularity` in
  `../scratch/elliptic.log`. All paths here are relative to the repo
  root. Test the actual
  `Distribution.singularSupport_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_forall_ne_zero`
  in `../scratch/LeviElliptic.lean`. Then test LeviRegularity.lean and
  SmoothLimit.lean there, in order. CheckLeviElliptic, PreLeviRegularity
  and PreSmoothLimit passed strict external probes with the upstream
  signatures as binders. These probes do not discharge the binders.
  The actual SmulLeft and SingularSupport imports built. SmoothDistribution
  at 658e2a33 identifies the continuous representative directly.
* C3–5. SchurProjection at c0712de6 and HorizontalProjectionTrace at
  9de98d24 give projection and complex trace d on the actual flow,
  including d = 0. LeviTrace at 54ba4335, LeviSymbol at 9c9a14b3 and
  LeviCoefficients at ed3fe0d8 give a globally smooth local operator
  with positive symbol. LeviDistribution at 529e6c09 and LeviSum at
  05239097 compute its distributional right side. The cofactor proof
  of smoothness of the inverse metric passed at 05dbb0af after the
  operator norm proof timed out. PrimitiveRestriction at bc9094ed
  identifies the weak matrix of a smooth potential, SmoothProjection
  at 816a63cd extends the identities to the entire chart. Next apply
  them to G/a and the almost everywhere determinant equality.
* C6 (integrator). Test `IsPositiveForm.chartGradient_of_projection`
  in `../scratch/ProjectionGradient.lean`, then extend its gradient
  identity from the same weak limit and prove |∇G|² = 2aG everywhere.
  This supplies the input to the Bochner argument D. The matrix itself
  is identified with the classical Hessian only almost everywhere.
* A3–4 (cone). CompactHolomorphic at 4133b73e, FiberFlow at 9c70a5c0
  and PrimitiveChain at 768ce1e9 give descent along chains of compact
  holomorphic images. AnalyticDescent at 6129b115, FiberRegular at
  e0ce67c7 and FiberSubmersion at 9ee76339 give an open invariant
  regular base. FiberChart at f03c85c7 and FiberBlocks at 2554e96f
  construct the local sections and weak blocks. FiberMetricLimit at
  81ce3026 combines them on a single flow. The proper projection,
  analytic descent law and chains remain assumptions. For the first
  step toward existence, test the real soliton equation against the
  pinned DG Hessian API, aiming for properness of f via PotentialGrowth.
  This requires the same real metric, Ricci and scale.
* F15–16 (primitive). PrimitiveInterpolation at 9d4c27bd and
  PrimitiveNormalized at 04160481 give mixed transgression.
  PrimitiveTraceMass at 6e514f15 reduces trace mass convergence to
  pushforwards and positivity. PrimitiveFixedVertical at 970b20e6
  and PrimitiveVerticalTest at 26e68131 prove interpolation invariance.
  PrimitiveAffine at 0b773f3a and PrimitiveDerivative at 4dcaf661 kill
  the distributional derivatives. PrimitiveConstantMeasure at a228d240
  gives the positive multiple of Haar measure. Apply this to all
  interpolations on one ball. Then use PrimitiveDominance at 4694ee01,
  PrimitiveSchurOrder at eee8ae27 and PrimitiveRatio at 6f701bb4 for the
  local determinant error, to eliminate the L¹ convergence hypothesis.
* B1 (volume). For direct-image positivity test
  `fiber_variance_le_of_annihilator` on a finite measure. The intended
  application uses the complex weighted Laplacian on a compact regular
  fiber. The desired bound is twice the variance of the complex scalar
  at most the mean Ricci curvature on the soliton gradient. The kernel,
  integrated Bochner estimate and differentiating the fiber density
  along the descended flow are still due.
* C1–2. SchurSaturation at d5daa836 and SchurHorizontal at 0328386d
  produce lifts preserving length. HorizontalRicci at 9f3ddc47 and
  HorizontalNull at 9054464a give nonzero Ricci-null vectors from
  volume equality at a positive base dimension. For 1.3
  [DenseCompact](../../test/LeanGeometryTests/ShrinkerDenseCompact.lean)
  at d13c7a09 proves compactness without D, assuming that equality on
  a dense set and one nonempty compact fiber in a base chart. These
  hypotheses remain to be proved. For 1.4 the scalar argument is
  checked but the splitting is open.
* S16. The positive-dimensional [client](../../test/LeanGeometryTests/ShrinkerSingularShrinker.lean)
  at 458e5d39 and the [point case](../../test/LeanGeometryTests/ShrinkerPointRigidity.lean)
  at 0c0ee485 passed the [fresh mathematical review](Review.md#theorem-15-independent-second-review)
  through 470aff93, including the projection and drift cutoffs.
  The [independent target](ConeExpectation.md) and verdict fix the
  scope. Root compatibility, author confirmation and final delivery
  checks are outstanding.

**S14–15.** The mixed test method in the
[review proposal](Review.md#proposed-shortcut-for-the-current-and-mixed-powers)
now has the following checks on this branch.

* [MixedProjectionNull](../../test/LeanGeometryTests/ShrinkerMixedProjectionNull.lean)
  at d5e84d17 cancels cutoff derivatives and proves that the discarded
  set contributes zero almost everywhere even for a degenerate tuple.
  It uses local inverses after completing the projection by one coordinate.
* [ProjectionMass](../../test/LeanGeometryTests/ShrinkerProjectionMass.lean)
  at 5c8c1fd3 uses Stokes against one on qⱼ ρ(u) ζ t. The signed
  densities have zero integral. All negative values are confined to
  a compact regular set. CutoffMass at 3aa51e20 gives integrability
  of the limit by Fatou.
* [AffineProjectionShell](../../test/LeanGeometryTests/ShrinkerAffineProjectionShell.lean)
  at f99241cd supplies the shell and the polynomial relation from
  the normal affine presentation. The perturbations have a common
  positive size. [ShellMass](../../test/LeanGeometryTests/ShrinkerShellMass.lean)
  at 1f72d088 removes them using the parallelogram law and multilinearity.

* [TestMass](../../test/LeanGeometryTests/ShrinkerTestMass.lean)
  at 7a419a6f bounds signed ambient Hessians by applying the positive
  estimate twice. [AffineRemoval](../../test/LeanGeometryTests/ShrinkerAffineRemoval.lean)
  at d8b97d91 gives the integral equality with no extra local mass
  assumption. Independent review covers this step and F7–10.
* [AffineRepresentative](../../test/LeanGeometryTests/ShrinkerAffineRepresentative.lean)
  at 80004b56 extends the equality to arbitrary complex matrix tuples
  and derives the compact regular test law by localizing a smooth
  representative. AmbientMixedChart at 70d79c94 proves independence of
  the regular chart. See the review below.

**S15 to S16.** AffineClosed at 4ca43b3e, CurrentTest at 2b6dbe03
and TestLocality at 7349d5be give compact support, additive scalar
tests and the finite partition argument. CurrentPotential at cc27bcfe
specifies the given current and its local potentials on all coefficients.
[CurrentPositive](../../test/LeanGeometryTests/ShrinkerCurrentPositive.lean)
at 3dbfeb72 proves positivity on decomposable tests from the Hessian
identity. [RadialCone](../../test/LeanGeometryTests/ShrinkerRadialCone.lean)
at a6984174 specifies the normalized metric and flows. GradientMoments
at 400cfd61 and AmbientMoments at 7bb566ab address every real power
including zero and the n! normalization. PointCone at c9a0a8ce addresses
the empty family of two-form components in dimension zero.

**S13 and S16 integrated.** The first Weyl build lost a concurrent read
of Lp.Exponent. Its retry and Harmonic.Analytic succeeded. WeakPotential
at 8e653b31 and RegularPotential at fff876ac use the actual imports for
a smooth representative. CurrentAgreement at dbdcdea0 identifies the
global current. NormalizedTorus at e3a49bb9 proves the joint volume
and radial assertions. SingularShrinker at c832c311 uses the given
current and its bounded weak local potentials. ChartLift at 248e704e
identifies the required lift with the immersion condition. The updated
client constructs the lift and converts all ambient gradient moments
against the unnormalized top wedge. The presentation and product
conventions are detailed in [the source index](README.md).

**S10 measure.** TruncatedVolume at 4af4f323 and AmbientProduct at
cac3431d recover the pushforward regular volume by strict truncations
for every positive reference metric. The convention is extension by
zero of the non-pluripolar measure. See [current targets](CurrentTargets.md)
and the [criterion](Criterion.md) for the distinct recursive product
and outstanding source convention.

**Previous S11–12.** The [affine rigidity test](../../test/LeanGeometryTests/ShrinkerAffineRigidity.lean)
at 7bbc32d8 now constructs positive coordinates, equations of the singular
set, the short finite projection and the canonical weight bound using
the same affine presentation. It proves the regular cone metric and
both pushforward volume identities including compact finiteness and
nullity of the singular complement. This does not yet identify the
given current there. The action on functions includes the complexified
dilations exp(−itξ). The compact torus alone acts by rotations.

[TorusFlow](../../test/LeanGeometryTests/ShrinkerTorusFlow.lean)
at eaf13139 now supplies both complex actions and all three regular
flow hypotheses from the infinitesimal rotation in affine coordinates.
SmoothAction proves invariance of the smooth locus by localization.
The charts have local ambient holomorphic lifts. Evaluation covers
all complex points. [CartierTensor](../../test/LeanGeometryTests/ShrinkerCartierTensor.lean)
and [CartierFamily](../../test/LeanGeometryTests/ShrinkerCartierFamily.lean)
convert an equivariant invertible module on the affine variety and
its tensor restriction into generating eigenframes on the same flow.

**Integration at 785e2ed5.** [TorusRigidity](../../test/LeanGeometryTests/ShrinkerTorusRigidity.lean)
uses Laurent coactions on functions and sections. Equivariance of the
anticanonical tensor on the smooth locus remains part of the geometric
input. It gives the real dilation pairing and rotation invariance,
a nowhere vanishing section and the regular cone geometry with
pushforward volumes. The strong public test passed. Independent review covers
the composite at 785e2ed5 and strict truncations at 4af4f323.
A new review must cover the weak and singular extensions.

**S7 checked.** On a compact neighborhood avoiding the other singular
points over u(o), apply the maximum principle with the penalty
|L−L(x)|² for L = (u,hᵢ) where hᵢ(x) ≠ 0. Its differential has a
nonzero kernel vector. Apply the estimate to φ and 2ψ−φ, both with
complex Hessian equal to the given positive form. This yields both
bounds from the local potential without a Hartogs assumption.
The regular vertex needs no projection.

**Method checked in W6.** On the affine model take ℓ = log ∑|hᵢ|² from
homogeneous equations of the singular set. LogSumSquares gives a
pluriharmonic lower support at each regular point. LogWeights gives
a global bound on |dℓ(∇f)| even with unequal real weights. Integrating
the gradient of ℓ times both smooth transitions gives uniform total
energy and vanishing energy on every inner f-sublevel. The cutoff
support is compact by properness on the ambient space. This bypasses
resolution for the particular tests here. ConeEquations groups equal
monomial weights before separating distinct real exponents.

**Background F1–13.** [Shrinker's limit](../../test/LeanGeometryTests/ShrinkerLimit.lean)
at 761f2dfa gives one shift b and one holomorphic gradient flow Φ with
F_t = exp(−2at)(f ∘ Φ_t + b) decreasing locally uniformly to a locally
Lipschitz G. G scales by exp(2at). The scalar estimate at aa45a234 gives
2 exp(−2as) ∫₀ˢ exp(2at) F_t dt → G/a locally uniformly by splitting
at a fixed large time. PrimitiveLimit at d99f7f7e gives the exact formula
ω_s = exp(−2as)ω + ddC U_s. PrimitivePairing at 04868dee identifies
the limit in directional weak Levi tests. PrimitiveVelocity at 01e4fd5f
identifies the limiting pairing on the gradient. PrimitiveGradient at
51924597 gives C¹ regularity of G and the derivative estimate.
[PrimitiveTensor](../../test/LeanGeometryTests/ShrinkerPrimitiveTensor.lean)
at 8545ea77 gives the C¹ potential, positive semidefinite limit
matrix, weak Hessian, coordinate change and homogeneity on one flow.
[PrimitiveSlice](../../test/LeanGeometryTests/ShrinkerPrimitiveSlice.lean)
at fc8a899a passes to the limit after restriction to any holomorphic
slice. PrimitiveCompactImage at e31b3b16 and PrimitiveDescent at
b20b379b give constancy on compact connected holomorphic images
and descent through a quotient. PrimitiveRestriction at 5f411041
compares two pulled-back matrices almost everywhere on the common
domain when the limiting potentials agree. PrimitiveBlocks at 4b5be51d
proves the horizontal block formula by comparison with one section.
PrimitiveSmooth at 5c849157, PrimitiveSchur at f5a9aba7, PrimitiveMass
at f1b09c47 and PrimitivePencil at 67458198 supply joint smoothness,
compact estimates, compact fiber integrals and differentiation of
finite multilinear expansions. Next derive the tested transgression
and determinant estimate for the actual forms. This
requires actual fibers in the final client. No uniform convergence of
metric coefficients has been established.
The pinned
DifferentialGeometry modules Flow.Complete and LinearGrowthComplete
are not exposed as build roots. Flow.CompactSupport built successfully
and its smooth-dependence theorem gives F4 without a support assumption.
The pinned Cheeger–Gromoll theorem needs a minimizing line. Two ends
do not supply it even for ℂ. Munteanu–Wang needs nonnegative sectional
curvature and everywhere positive Ricci. Neither eliminates A–D.

| Step | Owner | Next verified use | State |
| --- | --- | --- | --- |
| H1–H2 | volume, cone | VolumeVariation and GradientCartan give the trace and rotation identities | Checked, review through 05bf38c5 |
| H3–H4 | integrator | HamiltonLocal and Hamilton give the global constant and specialize to constant scalar | Reviewed through 35bef7a0 |
| R1 | integrator | Prove Ric(∇f,·) = 0 and infinitesimal invariance from the affine energy | Checked at ec382916 |
| R2 | volume | Differentiate gP = Ric | RicciEndomorphism at f98170a6 |
| R3 | cone | Constant first trace → constant higher traces → P² = aP and semidefinite Ricci | RicciTracePowers and RicciMoments tested on the algebraic inputs |
| R4 | integrator | Compose R1–R3 with only the original scalar and soliton assumptions | RicciSign reviewed at 498a1ba0 |
| S1 | cone | Remove the backward bounds from 1.5 using positive weights and a locally bounded potential at the vertex | ConeContraction at ba0adc0f |
| W1 | volume | Recover the uncut integral identity by Cauchy estimates and vanishing cutoff energy | ConeCutoff and local energy at f351ae9d |
| W2 | cone | Cauchy inequality for gradient pairings and the product chain rule | Reviewed at 901d4e16 |
| W3 | volume | Derive integrable uncut tests for sublevel-bounded u | ConeTestBounds at c6f47775 |
| W4 | integrator | Equip the same noncompact regular locus with smooth metric and gradient section, then apply compactly supported divergence | GradientDivergence and WeightedStokes reviewed at 72dd693d |
| W5 | integrator | Use the actual cutoff products in W4 to discharge both integral identities in W1 and W3 | ConeIntegration reviewed at ccaa5775 |
| W6 | volume, integrator | Obtain geometric cutoffs from a logarithmic potential | HomogeneousCutoff at b2cec1c6 and AmbientRigidity at e9ef9d69, reviewed |
| F1 | cone | Derive rescaled monotonicity on a shared interval from the actual shrinker | GradientMonotonicity at 8a26b713, reviewed |
| S2 | integrator | Differentiate the eigenform and construct the invariant potential | CanonicalPotential reviewed at 7217e2d8 |
| S3 | cone | Choose one frame from a weight decomposition and take the dual | CanonicalCoefficients reviewed at 7217e2d8 |
| S4 | volume | Transfer the actual weighted measure to the flat volume | ConeVolume reviewed at 7217e2d8 |
| S5 | integrator | Joint regular metric, measure and ambient radius | PolarizedCone at 3c04a405, reviewed |
| S6 | cone | Produce homogeneous defining equations from invariant polynomial zeros | ConeAffineEquations reviewed through dc90fbfe, ConeAffineFamily at d501ae64 |
| S7 | integrator | Bound the equivariant weight by the local potential | VertexWeight reviewed at dc90fbfe |
| S8 | volume | Construct u from the normal affine coordinate ring via codimension and Noether normalization | Reviewed at 3064852a |
| S9 | cone | Recover finite positive homogeneous generators from the algebraic torus | Reviewed at 5c9950a5 |
| S10 | integrator | Prove the global current and normalized measure identities including the singular set | AmbientProduct at cac3431d, AffineRemoval at d8b97d91 |
| S11 | integrator | Obtain complex flow, regularity and velocity from the Reeb action | TorusFlow at eaf13139, TorusRigidity at 785e2ed5 |
| S12 | cone | Construct the family of eigenframes from Cartier data | CartierFamily at 4d9f2ed7 and CartierTensor at 2cd3fe1f |
| S13 | cone, integrator | Bounded weak potential to a smooth regular representative | RegularPotential at fff876ac |
| S14 | integrator, volume, cone | Establish local mass and pass mixed tests through the singular set | AffineRemoval reviewed through d8b97d91 |
| S15 | volume, integrator | Recover the original current on all ambient test components | CurrentAgreement at dbdcdea0 |
| S16 | integrator | Use the original weak potentials, moments, current and polarization in one client | Positive dimension at 458e5d39, point at 0c0ee485, reviewed at 470aff93 |
| F2 | cone | Unique maximal trajectory and continuation by finite endpoint limits | GradientComplete at 928e6205 |
| F3 | volume | Metric speed, Cauchy criterion and limits | GradientEndpoint at a357bcb0 |
| F4 | integrator, cone | Smooth dependence and holomorphic slices of the complete flow | GradientFlow reviewed at 598f8344 |
| F5 | integrator | Pull back using the actual differential on all real times | GlobalMonotonicity reviewed at e994600c |
| F6 | integrator | Local Lipschitz estimates and convergence of normalized potentials | ShrinkerLimit at 761f2dfa |
| F7 | primitive, integrator | Time-integrated primitives and their Hessian | PrimitiveLimit at d99f7f7e |
| F8–9 | primitive | Identify the weak limit and prove C¹ regularity | PrimitivePairing at 04868dee and PrimitiveGradient at 51924597 |
| F10 | primitive | Construct the limit tensor and its transformation laws | PrimitiveTensor at 8545ea77 |
| F11 | primitive | Restrict to holomorphic slices before passing to the weak limit | PrimitiveDescent at b20b379b |
| F12 | primitive | Compare a local product chart with its restriction to a section | PrimitiveBlocks at 4b5be51d |
| F13 | primitive | Use Stokes to evaluate mixed transgression and control the Schur error | PrimitiveTransgression at f14fb3ef, PrimitiveEstimate at 8902ea33 and PrimitiveVertical at 6d967bef |

Local probes and checked scratch sources live in `/workspace/scratch`.
The resumption probe is `ResumeProbe.lean` there. It exposed the missing
Hamilton, global flow, fibration and splitting calls. Repeat with
`lake env lean -DautoImplicit=false -DwarningAsError=true` after building
the modules imported in the probe. Search the pins for equivalent
interfaces before relying on a name miss. Keep the pins fixed.

## Dependency graph and outstanding milestones

The [source record](Expectations.md) controls all input quantifiers,
single witnesses, dimensions, scale and endpoints. The integrator owns
each final client, tests and branch. The independent source reviewer owns
comparison to the manuscript. These milestones stay open until the
corresponding statements work from the stated inputs alone.

| Path | Required connection and present obstruction | Next consumer |
| --- | --- | --- |
| F | Construct a global holomorphic gradient flow with joint C² regularity. F1 gives the normalized speed bound for nonnegative Ricci. F2–F5 give global smooth dependence, holomorphicity and the actual differential. F6–12 give the weak limit. The determinant limit remains. | Rescaling in 1.2. RicciSign bypasses this step in the sign argument of 1.4 |
| A | From the smooth shrinker construct the Sun–Zhang polarized Fano fibration, global topology and descended dynamics. The regular fiber and horizontal data are currently inputs. | B, C, D |
| B | Use direct-image positivity on the regular base and justify the actual pushforwards, fiber cohomology, transgression and integrability for the rescaled forms. | FiberDensityCurvature, FiberDensityMass, FiberDensityConvergence |
| C | From A and B construct the limit form with regularity, prove the product identity for eigenvalues and extend the projection. | HorizontalSpectrum, HorizontalSubmersion |
| D | Prove the geometric Bochner identities and parallelism, completeness and flatness of leaves, and a global holomorphic isometric product with the regular fiber. The current projection arguments work in fixed tangent spaces. | CompactFactor, ProductSlice, ProductShrinker |
| Theorem 1.2 | A → B → C → D, then obtain one actual Gaussian product and the compact shrinking factor with nonnegative Ricci from the given metric. | 1.3 and 1.4 |
| Corollary 1.3 | Use 1.2 or the shorter route via dense volume equality in DenseCompact. | Compactness in the original topology |
| Corollary 1.4 | H + R → Ricci sign → 1.2 → ProductEinstein and RealProduct. Check the scalar convention and rigidity with trivial finite quotient. | Rigidity from constant scalar alone |
| S | Define the polarized klt variety and the singular shrinking current of Definition 2.7. Construct the invariant potential, contracting action and weighted measure on the regular locus. | W |
| W | Derive the weighted integration identity for the actual functions and measure, including cutoff limits at the singular set. Identify the vertex and establish the global singular volume equation. | ConeRigidity, ConeMetric and ConeMeasure |
| Theorem 1.5 | S → W → vanishing Ricci and cone geometry of the original current with its given polarization. Include nonisolated singularities. | Singular cone client |

## Delivery gate

At 470aff93 the 227 changed library modules and their 227 clients built
together with warnings as errors. The transitive audit covered 2225
declarations, 1372 private, finding only the three standard axioms
(see `../scratch/joint7.log`). Repeat after the extensions.
Root compatibility is building separately (see
`../scratch/root-build.log`).

Continue on the same branch with small checked commits and milestone pushes.
Update the current task, failed calls and dependencies as evidence changes.
Reopen affected client tests and reviews. Use the [verification commands](README.md#verification-at-41075170798357c5ed7378e1b75fbb74ac7a973b)
with the new proof revision. Check root compatibility separately.
A supporting proof, build, review, push or change of context leaves the
main task active. If a real constraint forces a stop, record the limiting
evidence, attempted repairs, durable revision, pending work and precise
restart step here. Once **all four** source clients and the repository
acceptance checks pass, run the contribution check against current main
and open exactly one PR. Upstream CI is required. Do not merge.
