# Research setup

Open the repository root in your local agent. Read [AGENTS.md](../AGENTS.md)
first. This workflow supports macOS and Linux. On Windows run the agent,
Git, Lean and both bundled tools in the same WSL2 Linux distribution.
No API key, external tool checkout, shared user account or experiment runner
is needed. Setup grants no permission to resume a paused project.

## First machine

- **Windows** — Follow [Microsoft's WSL instructions](https://learn.microsoft.com/en-us/windows/wsl/install).
  From administrator PowerShell use `wsl --list --online` and
  `wsl --install -d Ubuntu-24.04`. Restart if prompted, create the Linux
  user and check for version 2 with `wsl -l -v`. Continue in Ubuntu. Put
  the checkout in [the Linux filesystem](https://learn.microsoft.com/en-us/windows/wsl/filesystems),
  for example `~/src/LeanGeometry`. Avoid `/mnt/c` and synced folders.
  The tools need Unix permissions, file locks, FIFOs and file change events.
- **Ubuntu 24.04** — Install host packages with `sudo apt-get update` and
  `sudo apt-get install -y git curl ca-certificates python3 build-essential libsqlite3-dev zstd`.
- **macOS** — Install the Command Line Tools with `xcode-select --install`
  and use Python 3.11 or newer. Both platforms need SQLite 3.38+ with
  FTS5 and JSON, Rust 1.91+ with Cargo, and Elan on PATH.

If missing, install [Rust](https://rust-lang.org/tools/install/) and
[Elan](https://github.com/leanprover/elan) as the current user. Review their
installers first. These commands are for a new account.

```sh
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"
```

Use your own GitHub identity and Git credentials inside this environment.
Fork [LeanGeometry](https://github.com/FilSid/LeanGeometry) into your account.
For an existing checkout, check `git remote -v` and `git status -sb` first.

```sh
mkdir -p ~/src
cd ~/src
git clone https://github.com/YOUR-ACCOUNT/LeanGeometry.git
cd LeanGeometry
git remote add upstream https://github.com/FilSid/LeanGeometry.git
git fetch upstream
git switch --no-track -c research/my-topic upstream/main
```

For a **handoff** replace the last command with
`git switch --no-track -c research/my-topic upstream/BRANCH`, naming the
agreed research branch. Verify its commit and read its pause conditions.
If the branch predates this workflow, coordinate with the lead before
integrating it on the fork. A full merge from `upstream/main` also brings
unrelated research and can conflict with generated files. To carry only
a reviewed, linear infrastructure PR onto a clean branch, use its PR
number and exact base and head from the review. Fetch from the original
repository even when the fork was created with only the default branch.

```sh
git fetch upstream refs/pull/PR_NUMBER/head
git rev-parse FETCH_HEAD                # compare with the reviewed head
git log --oneline BASE_SHA..FETCH_HEAD   # inspect just these commits
git cherry-pick BASE_SHA..FETCH_HEAD
```

Stop on conflicts and inspect the affected paths. Keep topic-specific proof
order and scope. Replace references to a previous machine's wrappers with
the commands below. Uncommitted work, local checks and drafts stay on the
old machine. Never copy its credentials or build tree. For authorized pushes
use `git push -u origin HEAD`.

## Prepare the checkout

From a trusted root, the lead runs setup once. Pass the actual client
targets to prepare their imports and resolved references. This example
uses [BrakkePlane](../test/LeanGeometryTests/BrakkePlane.lean).

```sh
python3 scripts/research.py setup +LeanGeometryTests.BrakkePlane
python3 scripts/research.py doctor
python3 scripts/research.py search show LeanGeometry.MeanCurvatureFlow.Brakke.disappearing_plane --full --at LeanGeometryTests.BrakkePlane
```

Setup installs the pinned Lean release through Elan if missing, builds the
[bundled tools](../scripts/tools/README.md) offline with Cargo, fetches the
locked Lake dependencies and Mathlib cache, builds requested targets with
warnings as errors and indexes the project and dependencies. Allow room for
the toolchain, compiled dependencies, SQLite databases and temporary files.
With no targets you get source search and any existing compiled references.
To prepare an already provisioned checkout or refresh the tools after a
source change use `setup --prepared` followed by any targets. This skips
toolchain and cache downloads. Setup preserves saved drafts.

Before proofs, use [role-specific instructions](../AGENTS.md). For a new
multi-step topic keep [two short sections](../roadmap/agent-workflow.md#p26-leave-a-short-usable-handoff)
in `papers/TOPIC/Roadmap.md`. A single lookup needs no roadmap. Keep
independent reviewers in a fresh context and isolated checkout. They
start with `python3 scripts/focus.py --role reviewer` without a topic.

## Proof feedback

One lead starts `python3 scripts/research.py serve` in a foreground terminal
and waits for `ready`. Two local processes serve a trusted team, one for
[Megaloogle](premise-search.md) and one for incremental Beam diagnostics.
Check `python3 scripts/research.py status` from another terminal. Ordinary
index queries and fresh checks work with the session off.

Save each draft under `.research/drafts/` with one writer. Run commands
at the repository root. For `.research/drafts/Trial.lean` use the following
as needed.

```sh
python3 scripts/research.py errors Trial.lean
python3 scripts/research.py goal Trial.lean:3:3
python3 scripts/research.py hover Trial.lean:3:9
python3 scripts/research.py verify Trial.lean
```

Read `status`, `counts` and the first diagnostic. A successful preview
command can report Lean errors. `preview` gives all diagnostics. Goal and
hover positions count lines and Unicode code points from one. `verify` runs
fresh strict Lean. `identity` gives the current version and `strict_exit`,
which is null without a matching check in this session. `type MODULE NAME`
prints an interface. Group edits to one draft and queries to one module
to reuse loaded imports. Keep trusted code only in this workspace.

## Rebuild and check

Wait for active requests to finish. One lead stops the session before
building, refreshing the index, changing branches or replacing tools.

```sh
python3 scripts/research.py stop
python3 scripts/research.py build +LeanGeometryTests.BrakkePlane
python3 scripts/research.py index --scope branch
python3 scripts/research.py check test/LeanGeometryTests/BrakkePlane.lean
```

Use `index` without a scope if dependencies changed. The wrapper excludes
concurrent writers and uses Megalurbo's three compiler slots. Raw Lake
commands and editors can bypass this lock. On exit 75 or `STALE` discard
the result, stop, verify the revision, rebuild affected imports and clients,
refresh and restart. After an interrupted or failed build repair its inputs
and rerun the same targets. Restarting alone cannot fix stale products.

Use [batch checks](agent-feedback.md#checking-a-batch) for formal changes
and affected clients. Recheck any example in its real source location.
A preview, draft verification or batch record cannot establish
[mathematical acceptance](acceptance.md).

Local state consists of ignored drafts, compiled products, session files,
search indexes and explicit [check results](agent-feedback.md#checking-a-batch)
under `.lake/`. The workflow installs no hooks and collects no usage data.
Dependency downloads require network access. Search and proof feedback
use local resources.
