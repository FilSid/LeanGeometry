# Xu–Zhang proof roadmap

## Current task

Resume here after any interruption. Read [AGENTS.md](../../AGENTS.md),
[the research workflow](../../roadmap/agent-workflow.md), the
[exact four targets](Expectations.md) and this section. Check the actual
branch and uncommitted files before touching any draft. The branch is
`feat/xu-zhang-kahler-shrinkers`, with starting base `9e547bf3`.
The [previous results](README.md) and [independent review](Review.md)
cover the supporting work through `41075170`. The initial return point
was `9129b267`. No source claim has passed acceptance.

**Current task W.** Ricci nonnegativity at constant scalar now follows
without a supplied flow. The global splitting in 1.2 stays open. On the
regular locus in 1.5 put u = φ − f. Probe the pinned
`Global.integral_divergence_eq_zero_of_hasCompactSupport` from
`DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Support`.
For smooth compactly supported T apply it to exp(−f) T ∇u. The next
Lean goal is a smooth real metric with inner product `realMetricAt w`
from `hw : IsPositiveForm w` without CompactSpace. Then construct
the corresponding gradient section, compare its divergence in charts
with 2 tr(ddᶜu), and prove Δ_f u is a single constant via Hamilton and
ConeNormalization. This avoids guessing the drift from the Reeb weights.
The existing KAWA Stokes client uses CompactSpace and cannot accept the
regular locus. Keep only smooth tests in the final energy proof, since
both actual tests are smooth and the pinned theorem needs a smooth field.

| Step | Owner | Next verified use | State |
| --- | --- | --- | --- |
| H1–H2 | volume, cone | VolumeVariation and GradientCartan give the trace and rotation identities | Checked, review through 05bf38c5 |
| H3–H4 | integrator | HamiltonLocal and Hamilton give the global constant and specialize to constant scalar | Reviewed through 35bef7a0 |
| R1 | integrator | Prove Ric(∇f,·) = 0 and infinitesimal invariance from the affine energy | Checked at ec382916 |
| R2 | volume | Differentiate gP = Ric | RicciEndomorphism at f98170a6 |
| R3 | cone | Constant first trace → constant higher traces → P² = aP and semidefinite Ricci | RicciTracePowers and RicciMoments tested on the algebraic inputs |
| R4 | integrator | Compose R1–R3 with only the original scalar and soliton assumptions | RicciSign at 498a1ba0, review reopened |
| S1 | cone | Remove the backward bounds from 1.5 using positive weights and a locally bounded potential at the vertex | ConeContraction at ba0adc0f |
| W1 | volume | Recover the uncut integral identity by Cauchy estimates and vanishing cutoff energy | ConeCutoff and local energy at f351ae9d |
| W2 | cone | Cauchy inequality for gradient pairings and the product chain rule | Current |
| W3 | volume | Derive integrable uncut tests for sublevel-bounded u | Current |
| W4 | integrator | Equip the same noncompact regular locus with smooth metric and gradient section, then apply compactly supported divergence | Current |
| W5 | integrator | Use the actual cutoff products in W4 to discharge both integral identities in W1 and W3 | After W2–W4 |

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
| F | Construct a global holomorphic gradient flow with joint C² regularity. In the constant-scalar case H gives the speed bound along finite orbits. Local ODE solutions need manifold continuation and dependence on initial data. | Rescaling in 1.2. RicciSign bypasses this step in the sign argument of 1.4 |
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
