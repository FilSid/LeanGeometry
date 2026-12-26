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
push a topic branch, open the PR, comment and edit its body. Proceed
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

Check the whole diff against the destination's current `main`. Identify
the promised public results independently of any reports. Group internal
helpers with their callers. Follow [formal acceptance](docs/acceptance.md)
on the clean PR head, including the [reviewed build](docs/acceptance.md#build-provenance).
Compare the original task with the source index, callers, claims and
evidence. A missing promise can be absent from all reports. Check
[public effects](docs/public-interface.md) even for lock-only changes
and review changed definitions behind unchanged signatures.
[Batch multiple reviews](docs/acceptance.md#several-reviews-at-one-revision)
to run shared checks once. Keep reports outside Git.

Use a full clone with the complete history and objects of both branches.
For a shallow checkout, fetch the missing history with
`git fetch --unshallow` first. The local check and the
[CI collector](docs/acceptance.md#how-ci-reads-the-whole-pr) compare the
unique merge base to the PR head, including both paths of a move. This
works beyond GitHub's 3,000-file listing limit. There is no need to pass
individual files to `--plan` for a committed branch.

For example, with the destination remote named `upstream`, update its
tracking ref and check the branch and evidence together.

```sh
git fetch upstream refs/heads/main:refs/remotes/upstream/main
python3 scripts/check_contribution.py --base upstream/main --report "$report" \
  --expect LeanGeometry.GMT.Varifold.weight_apply
```

Repeat `--expect` per delivered main result and `--report` per certificate.
For a local result use its exact Lean name in any namespace. For
[upstream reuse](docs/acceptance.md#who-provides-the-result) use the
public entry point, e.g. `--expect LeanGeometry.Imports.Riemannian::norm_tangentSpace_vectorSpace`.
Include the matching `--log` for each [separate package](docs/acceptance.md#separate-packages).
Use just `--base upstream/main` for pure documentation or tooling outside
package paths. Even a comment in a library module can trigger the
[review reuse procedure](docs/acceptance.md#reusing-a-review).

For a report from elsewhere or a changed environment, `--replay` can
recheck main clients in a trusted checkout with current build products.
Fresh local issuance already ran those clients.

Before retiring a Lake project, follow the [migration and evidence
procedure](docs/package-retirement.md). Keep the old scope, supply a
review of the replacement at the same head and rehearse the entire
[cumulative diff](docs/package-retirement.md#repeatable-cumulative-preflight).
The file preview alone cannot establish a valid transition.

With authorization, use only the successful branch check's `Claim:`
lines. List each claim or retirement token once. For a large PR, use
[compact mapped claims](docs/package-retirement.md) and check the
expanded providers. Keep each complete comment and the description
within 65,536 characters. Split large reviews at issuance, preserving
each claim. Never truncate evidence.

1. Open the PR at the verified head. Keep it pending while incomplete.
   Post each complete report separately and put its `Certificate:` link
   outside Markdown comments in the body.
2. Read the actual body and linked comments back from GitHub. Check
   the destination, origin, SHA and contents against the saved files.
   Add `--body FILE` to the branch check to test the saved description's
   size, claims and link inventory offline. It cannot verify the live PR.
3. Check the [required job and receipt](docs/acceptance.md#how-ci-reads-the-whole-pr).
   Reissue for a new head, even after a README edit. Recompute coverage
   if the base advances. Recheck after edits to the body or comments.
   The [receiving team](docs/acceptance.md#receiving-a-contribution)
   can reuse current sound independent review. Leave merge to maintainers.

## Working from a fork

[Sync an older fork](https://docs.github.com/en/pull-requests/how-tos/work-with-forks/syncing-a-fork)
before relying on new instructions. [Actions on forks](https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#workflows-in-forked-repositories)
are disabled by default. Upstream CI may need approval to run on a fork PR.
Permission to run checks grants no approval of the mathematics.
