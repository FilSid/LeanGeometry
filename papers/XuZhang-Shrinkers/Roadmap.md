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

**Current task S5.** Starting at b6f94728, assemble the actual metric,
volume and radial conclusions of §4 in one theorem for a finite weight
family on the regular locus. The draft is
`/workspace/scratch/PolarizedCone.lean`. The independently reviewed
client [CanonicalPotential](../../test/LeanGeometryTests/ShrinkerCanonicalPotential.lean)
now supplies the invariant potential. Use A.exists_coefficients and
hw.exists_volume_of_anticanonical, then run hw.rigidity_of_homogeneous
with that same dual density Ω and the local metric weight bound.
Use hw.volume_eq_smul_of_ae_conePotential_eq and hw.radial_metric
on the same witnesses. Use Ψ.extend_homogeneous_potential with the
same shift, embedding and dense locus. Test the full result jointly.

**Next Lean test.** Remove the assumption of homogeneous singular
equations. For a finite sum ∑ᵢ exp(αᵢ t)cᵢ vanishing for every real t,
with pairwise distinct real weights, prove every coefficient zero.
Group repeated weights first. Apply this to polynomial generators of
the invariant singular ideal. This leaves the geometric construction
of the ambient action, charts, frame, local bounds near singularities,
and the current and Monge–Ampère statements open.

**Method checked in W6.** On the affine model take ℓ = log ∑|hᵢ|² from
homogeneous equations of the singular set. LogSumSquares gives a
pluriharmonic lower support at each regular point. LogWeights gives
a global bound on |dℓ(∇f)| even with unequal real weights. Integrating
the gradient of ℓ times both smooth transitions gives uniform total
energy and vanishing energy on every inner f-sublevel. The cutoff
support is compact by properness on the ambient space. This bypasses
resolution for the particular tests here. The algebraic construction
of the homogeneous equations remains open.

**Concurrent task F.** Both rescaled monotonicities at TeX 564–580
hold locally on the same trajectory with one transport for every v.
The next gap is continuation using completeness of the length metric,
followed by identifying the transport with the flow differential.
GradientTrajectory proves chart changes and uniqueness on overlaps.
Use GradientVelocity and the length metric to prove convergence at
finite endpoints, then obtain global curves and a jointly smooth flow.
On the current pins, directly building DifferentialGeometry.Analysis.ODE
modules Flow.Complete and LinearGrowthComplete fails with “unknown
module” despite the source files. The dependency exposes selected
roots only. Test Flow.CompactSupport, whose smooth dependence theorem
accepts complete fields. Keep the dependency and pins unchanged.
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
| S5 | integrator | Joint regular metric, measure and ambient radius | ConeVertex at b6f94728, assembly in progress |
| S6 | integrator | Produce homogeneous defining equations from invariant polynomial zeros | Next |
| F2 | cone | Unique maximal trajectory and continuation by finite endpoint limits | GradientTrajectory at 787d53b3 |
| F3 | volume | Metric speed, Cauchy criterion and limits | GradientVelocity in strict testing |
| F4 | integrator, cone | Smooth dependence and holomorphic slices of the complete flow | Testing imports and linearized ODE |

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
| F | Construct a global holomorphic gradient flow with joint C² regularity. F1 gives the normalized speed bound for nonnegative Ricci. Local ODE solutions need manifold continuation and dependence on initial data. | Rescaling in 1.2. RicciSign bypasses this step in the sign argument of 1.4 |
| A | From the smooth shrinker construct the Sun–Zhang polarized Fano fibration, global topology and descended dynamics. The regular fiber and horizontal data are currently inputs. | B, C, D |
| B | Use direct-image positivity on the regular base and justify the actual pushforwards, fiber cohomology, transgression and integrability for the rescaled forms. | FiberDensityCurvature, FiberDensityMass, FiberDensityConvergence |
| C | From A and B construct the limit form with regularity, prove the product identity for eigenvalues and extend the projection. | HorizontalSpectrum, HorizontalSubmersion |
| D | Prove the geometric Bochner identities and parallelism, completeness and flatness of leaves, and a global holomorphic isometric product with the regular fiber. The current projection arguments work in fixed tangent spaces. | CompactFactor, ProductSlice, ProductShrinker |
| Theorem 1.2 | A → B → C → D, then obtain one actual Gaussian product and the compact shrinking factor with nonnegative Ricci from the given metric. | 1.3 and 1.4 |
| Corollary 1.3 | Apply 1.2 with the given Ricci bound. Use compactSpace_of_ricci_pos at the specified single positive point. | Compactness in the original topology |
| Corollary 1.4 | H + R → Ricci sign → 1.2 → ProductEinstein and RealProduct. Check the scalar convention and rigidity with trivial finite quotient. | Rigidity from constant scalar alone |
| S | Define the polarized klt variety and the singular shrinking current of Definition 2.7. Construct the invariant potential, contracting action and weighted measure on the regular locus. | W |
| W | Derive the weighted integration identity for the actual functions and measure, including cutoff limits at the singular set. Identify the vertex and establish the global singular volume equation. | ConeRigidity, ConeMetric and ConeMeasure |
| Theorem 1.5 | S → W → vanishing Ricci and cone geometry of the original current with its given polarization. Include nonisolated singularities. | Singular cone client |

## Delivery gate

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
