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

In a checkout or fork, start from the repository root. Adapt any prompt
below to your geometry problem. The agent can infer the mode from your goal.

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

You can also start from [a specific theorem](../../roadmap/README.md).

> Work towards GMT-stack Proposition 14.6.2 on smooth closed embedded
> mean curvature flows. Check the source and the local Brakke definition.
> Start with the weight of the varifold of one smooth time slice. Identify
> what we can reuse, prove the missing step if possible and test it from a
> narrow import. Keep the time-dependent equality open until proved.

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
