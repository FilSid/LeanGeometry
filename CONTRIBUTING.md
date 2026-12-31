# Contributing to LeanGeometry

Each agent must first read the checkout's [AGENTS.md](AGENTS.md).
From any subdirectory use `cat "$(git rev-parse --show-toplevel)/AGENTS.md"`.

Exploring in a fork needs no upstream PR. For a contribution, group related
results, definitions, proofs and tests into a coherent addition that
others can import and use. A single substantial result can stand alone.
Keep shared choices such as a common subsequence together and separate
unrelated changes.

Please submit original contributions under the [Apache License 2.0](LICENSE).
Identify adapted material, its source, authors and terms. Keep the applicable
notices and check that you have the right to contribute it.

## Mathematical feedback

[Open an issue](https://github.com/FilSid/LeanGeometry/issues/new)
in ordinary mathematical language. A page, theorem number or link and a
short explanation are enough to start. You can question an assumption,
supply a counterexample, challenge an [errata entry](ERRATA.md), point to
an author's correction or request a formalization. A Lean file is optional.
For a build or documentation problem, a failing step and the expected
result help. Please remove private data from logs.

For a [first contribution](roadmap/README.md#contributing), choose an example,
bring a paper, textbook or lecture, or propose a reusable result of your own.
The current focus on GMT and flows leaves all areas of geometry open.
Write project documentation, code comments and commits in English.
Keep original quotations, licenses, credits and historical evidence intact.

## Before writing the proof

Check that the client applies the root file, including in a fork.
[Claude](CLAUDE.md) and [Copilot](.github/copilot-instructions.md) have
pointers. If loading is uncertain, supply the current file explicitly.
Check the first action against the request, including any read-only limit.
Confirm the intended destination, review capacity and permission to
push a topic branch and open the PR. Proceed
with authorized work when one action is unavailable. Preserve the
exact head, draft, reports, logs and pending steps for a publisher.

> I want to contribute [results and source]. Check existing work and try
> the proposed interface. Return the evidence or identify what's missing.
> Leave publication to me.

For a key formal result, arrange [independent source review](docs/acceptance.md#independent-source-review)
early, even for one prover. Authorizing the separate reviewer alone
grants no permission for a proof team or publication. If unavailable,
continue exploration and leave the affected delivery pending.

If the affected packages or evidence are unclear, preview proposed paths
with `python3 scripts/check_contribution.py --plan PATH ...`. This checks
paths and name syntax only. Use a Lean client to test whether a declaration
is available through the proposed import. The final branch check includes
the scope check.

## Before opening a PR

Start from the mathematical promise, including any later extension.
Cite the passage or specification, the precise statement and any limits.
Show a real use through the advertised import. Include the expected type
and `assert_no_sorry` in a [registered test](test/LeanGeometryTests.lean).
Run [strict checks](docs/agent-feedback.md#choosing-a-check) on changed
code and callers. Check affected definitions even when types still print
the same way.

On a clean committed branch with full history, use the destination
remote, here named `origin`. Use `upstream` instead when contributing
from a fork with that remote name.

```sh
git fetch origin refs/heads/main:refs/remotes/origin/main
python3 scripts/check_contribution.py --base origin/main
```

The check reads the [whole change](docs/acceptance.md#how-ci-reads-the-whole-pr),
including both sides of moves. For a shallow checkout fetch the missing
history with `git fetch --unshallow` first.

**For ordinary mathematics**, link or write the independent review in
the PR or existing source index. A short paragraph can cover related
results. Identify the reviewer and revision, compare the source with
the proof and actual use, and state the verdict and limits. No special
syntax, certificate comments or report replay are required. Recheck
affected mathematics after edits. [Reviewers](docs/acceptance.md#receiving-a-contribution)
check for omissions even when the branch check succeeds.

With authorization, submit the PR. Read back the actual destination,
head, description and review. Confirm the required `check` on the tested
merge, including strict builds, tests, independent clients and transitive
axiom audits for library changes. Keep work pending if review or checks
are missing. Leave merge to maintainers. The deployed base determines
the active rules.

## Packages and migrations

If the checker requests reports, follow the
[package and migration procedure](docs/acceptance.md#issue-the-result-automatically).
Keep the reports and logs outside Git. Repeat the branch check with
`--expect NAME` for each main target, `--report FILE` for each report
and `--log FILE` for each separate package. Check the complete description
with `--body FILE`. Use `--replay` on a trusted build when checking supplied
client output. Fresh local issuance already runs the clients.

For a [retirement](docs/package-retirement.md), verify the cumulative
change, live replacements and expanded provider list. Keep all obligations
of mixed changes. With permission post complete reports separately and
copy the successful check's claim lines and report links into the PR.
Read the submitted text back, including every linked comment. Keep each
comment and the description within 65,536 characters. Split large batches
at issuance. Reissue required reports on a new head and recheck coverage
if the destination advances.

## Working from a fork

Follow the [setup and handoff](docs/research-setup.md) to start a new project
or carry an existing research branch into your fork with its history.

[Sync an older fork](https://docs.github.com/en/pull-requests/how-tos/work-with-forks/syncing-a-fork)
before relying on new instructions. [Actions on forks](https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#workflows-in-forked-repositories)
are disabled by default. Upstream CI may need approval to run on a fork PR.
Permission to run checks grants no approval of the mathematics.
