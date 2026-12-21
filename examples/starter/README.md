# A first LeanGeometry project

[GeometryStarter.lean](GeometryStarter.lean) proves that a positive weight
times the backward Gaussian is positive before the terminal time. It imports
only the [Gaussian module](../../LeanGeometry/MeanCurvatureFlow/Gaussian.lean).

## Try it in a checkout or fork

With Git, Python 3.11 or later and Elan installed, run these commands from
the repository root to use the library's existing workspace and caches.

```sh
python3 scripts/prepare_paperlib_checkout.py
lake exe mathlib/cache get
lake build LeanGeometry.MeanCurvatureFlow.Gaussian
lake env lean -DwarningAsError=true examples/starter/GeometryStarter.lean
```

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

Two kinds of work drive large formalizations here. You can build a subject
from textbooks and lecture notes, or work backwards from a major theorem
and contribute the reusable results along the way. Give the agent your
goal and the source, such as a paper, chapter or Stack entry. In continuous
research the agent creates or resumes a short roadmap and starts the
next useful step. Ask for planning only if you want to discuss it first.

The agent calls on routine development for local work and formal acceptance
for each delivered result. You can request either separately. Expect a
[certificate or a report of missing evidence](../../docs/acceptance.md)
for each completed formalization task or milestone, including in a fork.
If you intend to contribute upstream, [preview the evidence](../../CONTRIBUTING.md)
for one reviewable result before extending the proof across many files.

Open the repository root in Codex or Claude Code. If your client does
not discover project instructions, start your prompt with this line.

> Read AGENTS.md and .agents/skills/geometry-research/SKILL.md before starting.

Adapt any prompt below to your problem. The agent can infer the mode
from your goal.

### Continuous research

This is the default for sustained work across all areas of geometry.
For example, you can start a topic in metric geometry with this prompt.

> Develop the basic relation between distance and path length in metric
> spaces. First find what the pinned libraries already prove. As a first
> milestone, show that the distance between the endpoints of a continuous
> path is bounded by its length, allowing infinite length. Reuse an existing
> theorem if possible. Check a constant path and record the next gap.

To check the agent's answer, compare it with Mathlib's
[`eVariationOn.edist_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/EMetricSpace/BoundedVariation.lean#L187-L199).
With path length expressed as total variation, the inequality already
holds for arbitrary maps on the interval.

### Working from a roadmap

Give the agent a goal, a few sentences of your own or a link to an
existing topic. No task table or separate start command is required.
For example, ask the agent
to plan from a [specific theorem](../../roadmap/gmt-and-mcf.md#first-joint-theorem)
and begin work.

> Work towards GMT-stack Proposition 14.6.2 on smooth closed embedded
> mean curvature flows. Check the source and the local Brakke definition.
> Sketch or reuse a short roadmap. Start with the weight of the varifold
> of one smooth time slice. Test the first marginal identity with the
> actual maps. If an input is missing, work on that input. Keep the
> time-dependent equality open until proved.

You can supply the roadmap directly in prose. This example specifies
the desired inequality and leaves the choice of lemmas to the agent.

> My aim is to compare intrinsic and ambient distances on a subset of a
> metric space. First show that every path in the subset has length at
> least the ambient distance between its endpoints. Then pass to the
> infimum over paths. Include the case of no connecting path. Choose the
> next missing step, reuse the pinned library and continue through the
> inequality. Leave equality for later.

One way to check the answer is to take points in the subtype and use
[`TauCeti.edist_le_intrinsicEDist`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Topology/MetricSpace/Intrinsic/Basic.lean#L65-L96).
The extended distance allows infinity. With no connecting path, the
infimum is over an empty type. No connectedness assumption is needed.

To resume [an existing topic](../../roadmap/gmt-and-mcf.md#resuming-the-tangent-plane-problem)
in a fresh session, try this prompt.

> Continue the tangent-plane problem in roadmap/gmt-and-mcf.md. Check
> the handoff against the current code and work in progress. Pick an
> unmet prerequisite of the almost-everywhere result and explain where
> it is used. Verify it in Lean and continue to the next milestone.
> Keep measurable choice separate.

To discuss the plan first, add “Only propose the roadmap and the first
test. Leave the checkout unchanged.”

To check a research decision without changing files, try

> I want the smooth-to-Brakke comparison, starting with the area of one
> slice. A colleague is already proving measurability of the tangent map.
> Find a different necessary step in the same milestone. Show where it
> will be used and give one test. Only plan, leaving the checkout unchanged.

For example, a countable Lipschitz cover would help establish rectifiability.
If the claimed proof arrives, check the actual map and measure before
using the result. See also the [proof reader example](../proof-view/README.md)
for comparing a source with an existing Lean implementation.

### Choosing how many agents work

One agent works by default. To opt in, add “Use parallel agents” to
any research prompt. The [parallel workflow](../../roadmap/agent-workflow.md#p24-coordinate-around-mathematical-statements)
aims for seven helpers plus the lead on substantial work, subject to
independent tasks and resources. Keep short proofs that share context
together. You can request a different number. For example,

> Use two helpers alongside the lead. One should check the source
> assumptions and one should look for existing Lean results. Let the
> lead own the edits and run the combined checks.

For a single session, you can ask for a later independent review.
Until it is complete, the formalization remains pending.

### Routine development

Try a small extension of the example you just ran.

> In examples/starter/GeometryStarter.lean, keep the strict positivity
> example and add a proof of nonnegativity for a nonnegative weight,
> including zero. Keep the same import. Run the starter check from the
> repository root.

### Formal acceptance

Try a read-only review of an [indexed theorem](../../papers/Huisken1990/README.md).

> Review Huisken (1990), Theorem 3.1, page 288, at this revision. Compare
> the Lean hypotheses, pole, sign and normalization with the original.
> Check the public statement, build, tests and transitive axioms. Separate
> source fidelity from proof verification. Report gaps and any checks you
> could not run, including missing source access. Leave the files unchanged.
