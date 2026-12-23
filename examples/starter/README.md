# A first LeanGeometry project

[GeometryStarter.lean](GeometryStarter.lean) proves that a positive weight
times the backward Gaussian is positive before the terminal time. It imports
only the [Gaussian module](../../LeanGeometry/MeanCurvatureFlow/Gaussian.lean).
You can also [ask a research question](#working-with-an-agent) without setup.

## Try it in a checkout or fork

With Git, Python 3.11 or later and Elan installed, run these commands from
the repository root to use the library's existing workspace and caches.

```sh
python3 scripts/prepare_paperlib_checkout.py
lake exe mathlib/cache get
lake build --wfail +LeanGeometry.MeanCurvatureFlow.Gaussian
lake env lean -DautoImplicit=false -DwarningAsError=true examples/starter/GeometryStarter.lean
```

**Exercise.** Keep the strict positivity proof and add nonnegativity for
a nonnegative weight, including zero. With the import unchanged and up
to date, rerun just the last command.

To build the example as a downstream Lake package, run
`cd examples/starter` and then `lake --keep-toolchain build --wfail`.
Elan reads the [root toolchain](../../lean-toolchain). The local dependency
`path = "../.."` uses your checkout, so edits on your branch are visible.
This package has its own manifest and may download dependencies again.

## Use a pinned Git revision in a separate project

Copy `GeometryStarter.lean`, `lakefile.toml` and the repository's
`lean-toolchain` into a new directory. Replace the entire `[[require]]`
block with the following dependency, using the full SHA of your chosen
commit from `git rev-parse HEAD` in the source checkout.

```toml
[[require]]
name = "LeanGeometry"
git = "https://github.com/FilSid/LeanGeometry.git"
rev = "<full commit SHA>"
```

Use your fork's URL if the commit is only on your fork. Run
`lake update LeanGeometry`, `lake exe mathlib/cache get` and
`lake build --wfail` in the new directory. Commit the generated
`lake-manifest.json` there to record the resolved dependencies.

## Working with an agent

Open the repository root in Codex or Claude Code and ask your question.
If needed, point the agent to [AGENTS.md](../../AGENTS.md).

> Can a plane disappear at the final time of a Brakke flow? What about
> the reverse jump?

The [endpoint test](../../test/LeanGeometryTests/BrakkePlane.lean#L13-L22)
allows disappearance and rules out appearance for a positive-dimensional
linear hyperplane of multiplicity one.

### Distance and path length

> In my fork, show that the distance between the endpoints of a path
> in a metric space is at most its length, even if the length is infinite.
> Check a constant path too.

With length defined by total variation, Mathlib's
[`eVariationOn.edist_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/EMetricSpace/BoundedVariation.lean#L187-L199)
works even without continuity.

> Continue on a subset of a metric space. Take the infimum over paths
> in the subset to compare intrinsic and ambient distances. Include
> points with no connecting path. Leave equality for later.

Apply [`TauCeti.edist_le_intrinsicEDist`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Topology/MetricSpace/Intrinsic/Basic.lean#L65-L96)
to points of the subtype. Intrinsic distance dominates ambient distance.
With no connecting path, the infimum is infinity.

Here or in a personal fork, the agent runs only [relevant local checks](../../docs/agent-feedback.md#choosing-a-check)
for exploratory work and reports the hypotheses and gaps. “Continue”
keeps the same goal.

### Working from a roadmap

Give a goal in your own words or link to a [theorem](../../roadmap/gmt-and-mcf.md#first-joint-theorem).
The agent sketches or resumes a plan and starts the next proof step.

> Show how a smooth closed embedded mean curvature flow gives a Brakke
> flow in GMT-stack Proposition 14.6.2. Compare the source with our
> definition. Start with the area of one slice and build on the existing
> experiment. Keep the time-dependent equality open until proved.

**To plan first**, try a narrower question.

> A colleague is proving the Lipschitz cover. Which other step can we
> take for the area of a slice? Suggest one test and leave files unchanged.

For instance, check chart smoothness at a fixed time, including an
endpoint. Can [`finite_inducedMeasure`](../../LeanGeometry/Huisken1990/InducedMeasure.lean#L244-L248)
then give finiteness of the area pushed forward by position?

**To resume**, name the [topic](../../roadmap/gmt-and-mcf.md#resuming-the-tangent-plane-problem).
After an [interruption](../../roadmap/agent-workflow.md#p267-recover-interrupted-work),
mention any separate drafts.

> Resume the tangent-plane problem in roadmap/gmt-and-mcf.md. Compare
> the last notes with the drafts and current code, preserving local
> edits. Recheck the last example and continue towards almost-everywhere
> existence. Leave measurable choice for later.

### Choosing how many agents work

One agent works by default. To opt in, say “Use parallel agents.”
Specify a number if you like. Otherwise the [team size](../../roadmap/agent-workflow.md#p24-coordinate-around-mathematical-statements)
depends on independent tasks and available resources. You can also
[authorize just an independent reviewer](../../CONTRIBUTING.md#before-writing-the-proof).

### Reviewing a theorem

> Review Huisken (1990), Theorem 3.1, page 288. Compare the hypotheses,
> pole, sign and normalization with the original. What does Lean prove?
> Report anything you could not check and leave files unchanged.

See the [paper index](../../papers/Huisken1990/README.md) and
[proof reader example](../proof-view/README.md).

For a final theorem, an agreed delivery or a contribution, the agent
automatically starts [formal acceptance](../../docs/acceptance.md#when-to-start-acceptance),
even in a fork. A result stays **NOT READY** until independently reviewed
and verified. Delivering the starter proof also requires
[downstream checks](../../docs/acceptance.md#separate-packages).
