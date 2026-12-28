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

**Now working on H.** Remove the affine Hamilton identity from
[the gradient-flow client](../../test/LeanGeometryTests/ShrinkerPullback.lean).
The next application must derive
`∃ c : ℝ, ∀ x, hs.positive.gradientSq f x = 2 * a * f x - c`
from an arbitrary complete shrinking metric `hs`, a constant complex
scalar and connectedness. The local proof should work on the regular
locus without completeness. At the resumed check the existing client
requires the identity, the global flow and its regularity separately.
The available metric log determinant derivative needs compactness.

| Step | Owner | Next verified use | State |
| --- | --- | --- | --- |
| H1 | volume | Trace the infinitesimal pullback as D log det(g)(U) + 2 Re tr DU for holomorphic U, with no compactness | Working in VolumeVariation |
| H2 | cone | Evaluate the same variation for ∇f and J∇f as 2ddC f and zero | Working in GradientCartan |
| H3 | integrator | Differentiate the two scalar identities via the holomorphic trace of the Jacobian, then use the soliton equation | Working in Hamilton |
| H4 | integrator | Use H1–H3 to remove the free energy identity in the Ricci sign client. Retest the noncompact and arbitrary-scale cases | Waiting for H1–H3 |
| H review | source_review | Reconstruct signs, normalization and hypotheses independently, test the integrated result | Expectations first |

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
| F | Construct a global holomorphic gradient flow with joint C² regularity. In the constant-scalar case H gives the speed bound along finite orbits. Local ODE solutions need manifold continuation and dependence on initial data. | GradientPullback for 1.4, rescaling in 1.2 |
| A | From the smooth shrinker construct the Sun–Zhang polarized Fano fibration, global topology and descended dynamics. The regular fiber and horizontal data are currently inputs. | B, C, D |
| B | Use direct-image positivity on the regular base and justify the actual pushforwards, fiber cohomology, transgression and integrability for the rescaled forms. | FiberDensityCurvature, FiberDensityMass, FiberDensityConvergence |
| C | From A and B construct the limit form with regularity, prove the product identity for eigenvalues and extend the projection. | HorizontalSpectrum, HorizontalSubmersion |
| D | Prove the geometric Bochner identities and parallelism, completeness and flatness of leaves, and a global holomorphic isometric product with the regular fiber. The current projection arguments work in fixed tangent spaces. | CompactFactor, ProductSlice, ProductShrinker |
| Theorem 1.2 | A → B → C → D, then obtain one actual Gaussian product and the compact shrinking factor with nonnegative Ricci from the given metric. | 1.3 and 1.4 |
| Corollary 1.3 | Apply 1.2 with the given Ricci bound. Use compactSpace_of_ricci_pos at the specified single positive point. | Compactness in the original topology |
| Corollary 1.4 | H + F → Ricci sign → 1.2 → ProductEinstein and RealProduct. Check the scalar convention and rigidity with trivial finite quotient. | Rigidity from constant scalar alone |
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
