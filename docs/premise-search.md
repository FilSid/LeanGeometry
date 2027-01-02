# Megaloogle

Try a known client first. Otherwise use the shared local index from the
repository root. One integrator [builds it](#build-or-refresh). Workers
query it directly. No service, model call, extra Lake dependency or change
to the proof files is needed.

## Pick the next call

Choose one query from the repo root. With the shell function
`premise() { python3 scripts/research.py search "$@"; }`,
use `premise find 'terms' --context` for an unknown name, `premise show NAME --context`
for a known name or `premise show NAME --at LeanGeometryTests.CLIENT` for a
branch declaration **and** one reference in a particular compiled example.
Use [the full type](#recover-a-known-interface) if the excerpt cannot
settle the next decision.
To see more sites use `premise uses NAME --examples --at LeanGeometryTests.CLIENT`.
With a current goal try
`premise suggest --at MODULE --goal 'TYPE' --context`. Reuse the supplied
import and source span. Expand only for unresolved questions.

`--context` returns up to two hits with signature excerpts, imports and
one reference when available. A reference can be in a statement.
Confirm the assumptions and actual application in Lean. If the index is
missing or stale, tell the integrator once and continue with
[local search](../.agents/skills/lean-search-discovery/SKILL.md#local-search-rules).

## Recover a known interface

Start with the checked call and the one relevant
[roadmap entry](../roadmap/agent-workflow.md#returning-to-a-topic).
When reusing batch evidence, [check the targets](agent-feedback.md#checking-a-batch).
If a question remains, choose the smallest query that answers it.

| Need | From the checkout with the function above |
| --- | --- |
| Location, excerpt and one resolved example reference | `premise show NAME --at LeanGeometryTests.CLIENT` |
| Section variables, instances, complete signature and structure field types | `premise show NAME --full` |
| The same type plus the term or tactic around a reference in an example body | `premise show NAME --full --at LeanGeometryTests.CLIENT` |

`--full` takes one fully qualified declaration from a built local
`LeanGeometry.*` module. It imports the definition via the pinned Lean
toolchain and uses Lean's signature printer and structure projections.
This costs one Lean slot and may take seconds. Use a trusted checkout.
Ordinary queries stay on the fast index path. The extra lines after
the first TSV row show the interface in Lean notation. Lean can omit
inferable arguments inside expressions. Check ambiguous applications
in the intended import environment.

With `--at`, Lean reads the test as data. It matches the origin, resolved
name and UTF-16 reference range in the client's `.ilean` to a parsed
`example` right-hand side. It returns a term or a top-level tactic
containing that site. This locates a reference inside the body, including
possible type annotations. It cannot establish logical dependence or
replace the actual client check. A mention only in the statement fails.
Ordinary `open` and simple local notation are supported. Unavailable
syntax or nonstandard examples may prevent a match. Inspect the site
with ordinary `show --at` and the surrounding source in that case.

Both paired lookups check the source and reference artifacts. Full
lookup also checks the object path, defining module and build timestamps.
Changed inputs during lookup, missing products or stale index entries
require checking the build. File times and sizes cannot detect all
dependency changes. Recheck affected clients after changes to imports,
types, witnesses or pins. Never execute a dependent edit in the same
tool call as the lookup that decides it.

## Query examples and options

```sh
premise() { python3 scripts/research.py search "$@"; }
premise find 'surface varifold' --kind def --scope branch --context
premise find 'dominated convergence integral' --scope upstream --context
name=LeanGeometry.MeanCurvatureFlow.Brakke.disappearing_plane
premise show "$name" --context
premise show "$name" --at LeanGeometryTests.BrakkePlane
premise show "$name" --full --at LeanGeometryTests.BrakkePlane
premise uses "$name" --examples
premise similar "$name" --context
premise suggest "$name" --at LeanGeometryTests.BrakkePlane --context
```

- **Unknown name.** Start with distinctive mathematical nouns in English.
  Try the conclusion, a hypothesis or an equivalent phrase. Narrow with
  `--kind def`, `lemma`, `module` or `private`. Try a short Lean identifier
  in a second pass. A miss can reflect different terminology.
- **Known name.** `show` gives a bounded source signature. `uses` points to
  callers, including examples. `deps` reverses the direction. Both point
  to the first **use** in the caller. Read just the surrounding lines.
- **Paired lookup.** `show NAME --at CLIENT` requires the full resolved name
  and checks the defining module as well as the example reference. It fails
  on a missing match, a stale declaration or a client artifact older than
  its source or the defining reference artifact. Without `--full`, excerpts
  may omit section variables or end inside a binder. Verify the intended application through the
  [strict check](agent-feedback.md#checking-a-batch) before relying on them.
- **Compiled example.** `uses NAME --examples` narrows the branch index
  to candidate test modules and looks for exact resolved references in
  their current `.ilean` files. Supply `--at LeanGeometryTests.CLIENT`
  for a specific test even before the index refresh. The caller must
  be a Lean `example`. A lone import or `assert_no_sorry` does not
  count. A line can be part of the example's statement. Inspect the
  proof when that distinction matters. A missing or older client artifact
  is reported and skipped, or fails the explicitly targeted lookup.
- **Similar proofs.** `similar` finds declarations sharing rare resolved
  references. Inspect the corresponding proof near the shared use.
- **Missing premise.** Give `suggest` fully qualified names of known
  ingredients and the importing module with `--at`. This limits seeds,
  witnesses and candidates to indexed imports, excluding the client
  itself. Direct imports count. Deeper edges must be public unless reached
  through an unbroken chain of `import all` directives. Inspect up to
  five suggestions, especially for deeper imports. Check hypotheses,
  section variables and the intended use in Lean.
- **Goal available.** Add `--goal 'TYPE'` and optionally repeat `--hyp 'h : TYPE'`
  for relevant local hypotheses. A single quoted Infoview state containing
  `⊢` also works. The engine compares words and relation symbols with
  indexed signatures. It never executes this text. Reuse the current
  state if available. No extra Lean invocation is needed to search.
  When you omit the seeds, supply both `--at` and `--goal`. This tries to
  infer up to 32 seeds from full names and unambiguous indexed identifiers,
  prioritizing the target. Local names and notation can be ambiguous.
  If no seed resolves, use `find` and supply a few known names explicitly.
- **Check the conclusion.** For a small shortlist of fully qualified names,
  use a trusted local Lean pattern in the intended import environment.
  `match` calls Lean once for all names. It executes Lean input and may be
  much slower than the index. Count it against the normal compiler budget.
  Only the pattern holes are flexible. A repeated named hole must match
  the same term. Lean holds the declaration's binders fixed, so a result
  requiring specialization may be missed. Check hypotheses at the caller.

```sh
premise match Init '(?a : Nat) + ?b = ?b + ?a' Nat.add_comm Nat.add_assoc
premise find 'add comm' --scope upstream --match Init '(?a : Nat) + ?b = ?b + ?a'
```

The second form sends the first 32 hits per index (more if requested
with `-n`) to the same Lean filter, skipping stale and source-only hits.
The module must already build. Use only trusted terms for either form.
An empty shortlist says nothing about the rest of the environment.

Index results are tab-separated names, locations and evidence. Use `-n` to limit
the entire reply (two with `--context` or `--examples`, otherwise four).
Use-site excerpts are limited to 240 characters on a single line.
Signature excerpts may end mid-declaration.
Text and signature search interleave
branch and upstream hits. Reference queries default to the branch. Use
`--scope upstream` for upstream-internal references. A reference in one index
does not add that module to the other index. The graph records elaborator
references, including statements, and is incomplete without fresh `.ilean`
files. Source hits can have unqualified names. Inspect private helpers as
examples only. Source parsing is approximate.

Share the import, name and smallest checked call with workers who need
it. Link its test or exact location once. Reuse it until the interface,
imports or pins change. Keep candidate lists, speculative failures and
raw logs local. Recheck the intended use with [strict feedback](agent-feedback.md#choosing-a-check).
Megaloogle reads local files only. For a costly gap, coordinate a
[single external search](../roadmap/agent-workflow.md#when-a-newer-dependency-might-help).

## Build or refresh

Follow [setup](research-setup.md#prepare-the-checkout) once. After edits
or builds, stop the session and refresh the project index. Repeat without
`--scope branch` after dependency, format or pin changes.

```sh
python3 scripts/research.py index --scope branch
```

The two databases live under `.lake/megaloogle`. The writer checks file
timestamps and sizes and publishes a transaction per database. Queries check
the pins and flag changed returned files with `STALE`. Rebuild affected
clients and refresh before relying on missing hits or indirect evidence.
Use `--scope branch` explicitly if only that scope is indexed.

`show --full` uses the [local session](research-setup.md#proof-feedback)
when ready. A cold lookup or `match` runs fresh Lean. Check the integration
in a throwaway project with `python3 scripts/tools/test_research.py`.

## Ranking and limits

Text search weights names, documentation and signatures using
[FTS5 BM25](https://www.sqlite.org/fts5.html#the_bm25_function). It splits
identifiers and expands a small set of mathematical abbreviations. The branch
first tries all search terms. On the larger upstream index, start with the
rarest matching term and another keyword. Widen when needed. Resolve an
exact public name separately and rerank up to 100 text hits per pass.
Exact identifiers take priority. A reference bonus of at most 20% uses
the whole index, including later clients. Use `suggest --at` for a
recommendation restricted to imports.

Suggestions combine four kinds of evidence. Each row shows one witness.

| Marker | What to check |
| --- | --- |
| `via=X` | X refers to a seed and to the candidate. |
| `shared=X` | The candidate itself refers to seed X. |
| `used_by=X` | Seed X refers to the candidate. |
| `import=M` | M is a direct import and the last name component shares a word with a seed. There is no use site. |

Up to 1,024 callers survive a first pass favoring rare shared inputs.
The strongest 32 vote for their references, favoring focused callers.
The ranker gives greater weight to voters sharing rare lemma inputs.
It rewards shared definitions and penalizes definitions absent from both
the seeds and their references. A direct import containing no seed is a
clue to a missing premise. The strongest co-use candidate, if any, stays
in the first three. Direct imports can still crowd out deeper results.

With a goal, the ranker rewards symbols in the goal that are missing
from the known signatures and hypotheses. It also compares conclusions
and their operators. This is a bounded source-text approximation. It
cannot perform type inference, unification or unfolding. The same
candidate pool is used when explicit seeds are supplied. Statements
and proof bodies both supply edges. Check applicability at the caller.

The library roots are listed in [megaloogle.roots](../megaloogle.roots). The index
covers project and dependency library sources, plus resolved uses in
project tests. It excludes scratch work, reviewer notes, dependency tests
and Lean's own sources. Reference graphs are per scope. For example,
to find **project** callers of a Mathlib theorem, use `uses` on the branch
with the fully qualified Mathlib name.
