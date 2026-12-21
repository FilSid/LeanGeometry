# Contributing to LeanGeometry

Start with one result that someone else can state, import and check.
If you are formalizing a paper, keep the whole goal on the [roadmap](roadmap/README.md).
Choose a useful first milestone with its definitions, proofs and tests.
Keep steps that require the same witness together. Separate unrelated
changes so a reviewer can tell exactly what each contribution establishes.

## Before writing the proof

Open the repository root. Codex can read [AGENTS.md](AGENTS.md), Claude
Code can import it through [CLAUDE.md](CLAUDE.md), and supported Copilot
clients have [repository instructions](.github/copilot-instructions.md).
Check what your client loaded. If needed, give it this prompt.

> Read AGENTS.md and .agents/skills/geometry-research/SKILL.md. I want
> to contribute [result and source]. Check existing work and review
> requirements first. Identify the first claim, its public import and a
> small test. Continue through that milestone. Return the evidence or
> identify what still needs review. Leave publication to me.

A fork carries the instructions. Starting a fresh reviewer also depends
on client support and your permission. To authorize just that step, add

> Use one separate agent with a fresh context for independent review.
> Give it the source and goal first. Let it derive the expected use before
> it reads the implementation or earlier reviews.

If that is unavailable, use an independent human or a later independent
session. Keep the result pending until reviewed.

Look for a matching declaration or ongoing contribution. Try the proposed
interface on a concrete client before extending it across many files.
Check that the package builds and audits any new module. For a new
subject or a large change to shared definitions, an early draft
or discussion can save both sides work. Obtain permission before posting.
Preview the expected evidence locally, even for files that do not exist yet.

```sh
python3 scripts/check_contribution.py --plan LeanGeometry/GMT/Varifold/Basic.lean \
  --expect LeanGeometry.GMT.Varifold.weight_apply
```

## Before opening a PR

Follow [review and formal acceptance](docs/acceptance.md). Arrange a
reviewer independent of the proof author. Keep the report outside Git so
its revision stays current. Check the committed branch against an up-to-date
local reference to the **destination** repository's `main`. For example,
if that remote is called `upstream`, run from a clean checkout

```sh
python3 scripts/check_contribution.py --base upstream/main --report "$report" \
  --expect LeanGeometry.GMT.Varifold.weight_apply --replay
```

Replace the example with the main results promised by the contribution.
Repeat `--expect` for each delivered public name and `--report` for each
certificate. Copy the printed `Claim:` lines into the PR body. Pick the
targets from the task and diff independently of the submitted reports.
Group internal helpers with their caller.

Use `--replay` only with a trusted checkout and current build products.
It runs Lake and Lean locally. Omit that flag to check records without
running the checkout's Lean code. For [separate packages](docs/acceptance.md#separate-packages)
pass `--report` and the corresponding `--log` for each package. Use
just `--base upstream/main` for pure tooling or documentation changes
outside paths flagged by `--plan`. Even a comment edit inside a library
module can trigger the [review reuse procedure](docs/acceptance.md#reusing-a-review).
The preview issues no certificate and publishes nothing. GitHub's file
list and the destination's rules govern the PR.

With authorization, attach the reports to [the PR](docs/acceptance.md#before-merging-into-main).
Keep incomplete work in draft. A new head needs current evidence.
LeanGeometry requires independent review of the mathematics. The reviewer
can be a separate agent and does not need a GitHub account with approval
rights. The [receiving team](docs/acceptance.md#receiving-a-contribution)
can use your independent review directly after checking the scope and
evidence. If a gap is identified, fix it on the same PR, recheck affected
uses and supply current evidence. When reusing prior analysis the independent
reviewer cites the original commit and what still applies in the comparison.
The receiving team needs no second certificate.

## Working from a fork

A fork carries the files at the chosen revision. [Sync an older fork](https://docs.github.com/en/pull-requests/how-tos/work-with-forks/syncing-a-fork)
before relying on new instructions. Check your client's settings and your
own repository's rules separately. [Actions on forks](https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#workflows-in-forked-repositories)
are disabled by default. When you open a PR back to LeanGeometry, the
upstream repository runs its checks and may require approval to start
them. Permission to run checks grants no approval of the mathematics.
