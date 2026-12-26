# A first LeanGeometry project

[GeometryStarter.lean](GeometryStarter.lean) proves that a positive weight
times the backward Gaussian is positive before the terminal time. It imports
only the [Gaussian module](../../LeanGeometry/MeanCurvatureFlow/Gaussian.lean).
You can also [ask a research question](#working-with-an-agent) without setup.

## Start in a browser

- To read an argument, compare [disappearance and the reverse jump](../proof-view/README.md)
  or follow a [correction](../../ERRATA.md) to its source. No installation is needed.
- To find code, open the [topic and source index](../../docs/knowledge-map.md#topic-and-source-index).
  The first column links to a module. Prefix **both** columns with
  `LeanGeometry.` to obtain the import and the name to check. For re-exports,
  follow the imported file or search the repository for the final name.
  Compare the hypotheses with the linked client before using a result.
- To edit a proof, use the two commands below. For a sustained project on a
  personal or cloud machine, switch to the [full checkout](../../README.md#getting-started).
  A generic online Lean session needs the same packages to resolve these imports.

## Try it in a checkout or fork

With Git and Elan installed, run these commands at the repository root.
The [Mathlib-only configuration](mathlib.toml) uses the existing root
manifest and fetches just the packages needed by Mathlib. The two imports
below cover the Gaussian example at the current pin.

```sh
lake -f examples/starter/mathlib.toml exe mathlib/cache --cache-from=master get \
  Mathlib.Analysis.InnerProductSpace.Calculus Mathlib.Analysis.SpecialFunctions.Pow.Deriv
lake -f examples/starter/mathlib.toml --wfail lean examples/starter/GeometryStarter.lean -- \
  -DautoImplicit=false -DwarningAsError=true
```

If Elan cannot download Lean, check access to the release host. You can
also get the matching [official release](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
for your platform. Verify the archive against the published digest, extract
it and run `elan toolchain link "$(cat lean-toolchain)" /path/to/extracted-directory`
in a fresh Elan installation. The directory must contain `bin/lean`.
Confirm `lean --version` at the repository root.

**Exercise.** Keep the strict positivity proof and add nonnegativity for
a nonnegative weight, including zero. With the import unchanged and up
to date, rerun just the last command.

The `-f` commands keep local outputs in `.lake/mathlib-build` and share
the pinned dependency checkouts with the main build. Never run `lake update`
with this file as it would rewrite the shared manifest. For other dependencies,
the default editor environment or full verification, use the
[regular workspace](../../README.md) without `-f`.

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

Use your fork's URL if necessary. Unlike the Mathlib-only checkout,
a Git dependency resolves the full source graph, including PaperLib,
even for this small proof. Allow several GiB for sources. The following
commands in the new project limit **Mathlib artifacts** to the Gaussian
example and skip Mathlib's automatic cache download during the update.

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update LeanGeometry
lake exe mathlib/cache --cache-from=master get \
  Mathlib.Analysis.InnerProductSpace.Calculus Mathlib.Analysis.SpecialFunctions.Pow.Deriv
lake build --wfail
```

Lake can warn about missing manifests **inside** the five local packages,
`DifferentialGeometry`, `OpenGALib`, `FormalPapers`, `RemovableSingularityLean`
and `gmt_foundations`. Check that the
new project's `lake-manifest.json` records them under the pinned checkout
and commit that manifest. Subsequent builds need no update.

Put an additional client under `GeometryStarter/`, e.g. `GeometryStarter/Wider.lean`,
and build it with `lake build --wfail +GeometryStarter.Wider`.
Use [public imports](../../docs/architecture.md#public-imports-and-compatibility)
for names in exported theorem statements. Cross-package imports can require
Python 3.11+, generated compatibility sources and
[more Mathlib artifacts](../../docs/agent-feedback.md#starting-with-a-single-topic).

### Reproduce a result from a source revision

For example, the [unit tangent certificate](https://github.com/FilSid/LeanGeometry/blob/9e418a5cf0700eae68bc0fd9f7f5c2cf5d5c3b94/0e54ddf7f9ff3d4f597a0c61edd40f318bef12c2/certificate.md)
identifies a particular source commit. To repeat its mathematical client
on a fresh machine with Git, Elan and Python 3.11 or later, use a separate
checkout. The commit supplies `lean-toolchain`, the Lake manifest and
the compatibility sources. Keep the committed lock. Only this historical
revision needs the sparse setup command below.

```sh
git clone https://github.com/FilSid/LeanGeometry.git tangent-check
cd tangent-check
git switch --detach 0e54ddf7f9ff3d4f597a0c61edd40f318bef12c2
python3 scripts/check_dependency_lock.py
python3 scripts/prepare_paperlib_checkout.py
lake exe mathlib/cache --cache-from=master get
lake build --wfail +LeanGeometryTests.TangentTransfer
lake env lean -DwarningAsError=true test/LeanGeometryTests/TangentTransfer.lean
```

Read the [argument](../../papers/GMT-stack/README.md#unit-tangent-transfer)
and compare the client with the source at the selected revision. This
rechecks one application. For the historical decision, match the full
source hash with the certificate, its comparison base and the **separate**
[evidence commit](https://github.com/FilSid/LeanGeometry/tree/9e418a5cf0700eae68bc0fd9f7f5c2cf5d5c3b94).
Follow the [archive instructions](https://github.com/FilSid/LeanGeometry/tree/evidence/p6)
to check the recorded digests. An incremental build cannot reissue that
decision or establish [build provenance](../../docs/acceptance.md#build-provenance).

To resume instead, use the [saved proof and remaining goal](../../roadmap/agent-workflow.md#p267-recover-interrupted-work)
at the correct commit. A clone cannot recover an unpushed draft. A lock
identifies sources but cannot keep remote Git objects, tools or a paper
online. Retain permitted copies of critical inputs and their provenance.
A cache miss may cost a rebuild. A missing source requires recovery of
the exact version or a separately checked migration.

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
