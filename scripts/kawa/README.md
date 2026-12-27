# Kernel replay for the KAWA imports

This ports the [project and Qin checks](https://github.com/FilSid/LeanGeometry/tree/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/scripts)
to the [integrated imports](../../docs/kawa-imports.md). Keep the
[historical log](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/scripts/ExternalReplay/results.log)
separate from each new run.

## After a strict root build

Use Python 3.11 or later and the pinned Lean distribution including
`src/lean/Lean/Replay.lean`. Run the source audit, then replay the compiled
modules in the matching Lake environment. For example, in Bash at the root

```bash
set -euo pipefail
roots=(LeanGeometry.KahlerRicciFlow.{NegativeClass,PotentialAndVolume,LegacyLecture,LegacyIntegration})
python3 -B scripts/check_external.py --files-only
lake env python3 -Bu scripts/kawa/replay.py project --verbose "${roots[@]}"
lake env python3 -Bu scripts/kawa/replay.py adapted --verbose "${roots[@]}"
```

The entry modules can also come from `--roots-file FILE`, one name per
line. The driver resolves resources relative to the script. Outside Lake,
supply the build's `LEAN_PATH` and `--lean /path/to/lean`. The driver
uses one Lean thread and writes fresh products in a temporary directory.
Keep the inputs and compiled products fixed for the entire run.

* `project` selects the modules in the roots' top-level namespaces from
  Lean's private import graph. It replays their safe declarations without
  a heartbeat limit and checks the resulting transitive axioms.
* `adapted` selects every reachable `DifferentialGeometry` module from that
  same graph. It checks the maintained list, source bytes against the
  [source map](../../external/differential-geometry/SOURCE_MAP.json),
  and the compiled headers against Lean's source header parser. Supply
  `--git-tree PATH` to verify all recorded upstream IDs in this closure
  against the pinned Git commit as well.
* `original --qin PATH` checks each source directly against the pinned Git
  tree in that checkout, or in a separate `--git-tree PATH`. Use the
  independent build's environment. For the historical child package the
  project roots are `LeanWorkspace.KAWA KAWANegative KawaQin`. Pass those
  same roots to `original` to find all the Qin imports.
* Both Qin modes check where Lean found each object. The expected
  directory defaults to `.lake/build/lib/lean` under the Qin sources.
  Use `--objects DIR` for a separate build, or to require one explicit
  provider directory for project mode.

## Coverage and timeouts

The inventory includes empty modules and private declarations. Unsafe
and partial records are listed separately under Lean replay semantics.
Repeated safe names must be identical theorem records including their
proofs. Transitive traversal permits only `propext`, `Classical.choice`
and `Quot.sound`. Lean imports prerequisites outside the replay interval.
A target already present in that environment fails the check.

For Qin, the script checks the compiler revision and installed replay
source digest before changing the namespace, function name and per-declaration
limit to 35,000,000 raw heartbeats. Only a deterministic kernel timeout
allows a fallback. The entire module is compiled again with warnings fatal.
The driver compares all private-level `ConstantInfo` records by name, including
proofs and the unsafe and partial records. Lean expression equality here
allows alpha equivalence and ignores binder annotations. This compares
each provider with its own fresh compilation. It does not compare proofs
across providers or recompile all prerequisites.

Use `--inventory-only --verbose` for module numbers. For a segmented Qin
run, perform `--audit-only` first, then use `--replay-only --start N --end M`
for each inclusive interval. Cover the full inventory once with no gaps,
keeping the same roots in the same order. After interruption resume just
after the last successful `OK` or `MATCH`. Use `--source-only N` to repeat
the independent comparison for one module. Report the two methods separately.

## Reviewing complete runs

Save full stdout from a single uninterrupted `adapted --verbose` run. For
the coexistence comparison add the historical verifier's full stdout.
Strip runner timestamps first and retain the raw logs. Run at the checked
revision so the adapted source map matches the inputs.

```bash
python3 -B scripts/kawa/review.py --adapted adapted.log --original original.log > timeouts.tsv
```

For a quiet historical run also pass `--inventory old-verbose.log` from
the same historical inputs (`--audit-only --verbose` suffices). That run
emits a checkpoint every 50 modules and at the end. The reader checks
those markers, each timeout and match, and both method totals against
the verbose inventory. It cannot recover missing per-module direct
markers. Omit `--original` and `--inventory` for the adapted run alone.

Inspect every row in the TSV separately. Confirm the timed-out declaration,
its provider, the fresh comparison of all entries and the source identity.
The two runs can have different module orders and timeouts. The reader checks
log consistency. Review the revision, actual command, exit status, input and
log digests independently before using a record as evidence.
