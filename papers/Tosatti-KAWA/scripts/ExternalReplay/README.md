# Segmented kernel checks for Qin dependencies

> Historical record. The [original projects](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/README.md) preserve their own sources, commands and locks.
> Consult the [current import guide](../../../../docs/kawa-imports.md) and [kernel replay instructions](../../../../scripts/kawa/README.md) for the main library.

This directory checks the Qin dependencies used by KAWA. The full verification command targets the project's pinned [Qin commit](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) and Lean 4.36.0. It requires Python 3.9 or later, Git, a built QinBridge and the toolchain's `src/lean/Lean/Replay.lean`. The script uses the Python standard library. It writes temporary build outputs to the system temporary directory and removes them automatically on completion.

## Running the checks

Run from the paper's `QinBridge` directory. Once the Lake dependencies and compiled files are ready, the following command checks the entire axiom closure, then starts replay at the first module.

```sh
lake env python3 ../scripts/ExternalReplay/verify.py
```

For segmented runs first check all axioms, then specify each segment by an inclusive interval. Each interval verifies only its own declarations, importing prerequisites outside the interval from compiled files. After an unexpected interruption, resume after the last module confirmed successful. To cover the whole library, the intervals must cover entries 1 through 1383.

```sh
lake env python3 ../scripts/ExternalReplay/verify.py --audit-only
lake env python3 ../scripts/ExternalReplay/verify.py --replay-only --start 1 --end 760
lake env python3 ../scripts/ExternalReplay/verify.py --replay-only --start 761 --end 770
lake env python3 ../scripts/ExternalReplay/verify.py --replay-only --start 771 --end 1383
```

Use `--inventory-only --verbose` to see the full order, declaration count per module and excluded compiler auxiliaries. Use `--source-only 770` to recompile a single module and compare proof terms. Segmented commands also accept `--verbose` to print a success marker for each module. The source and Git tree default to `.lake/packages/DifferentialGeometry`. Use `--qin` for another source directory or `--git-tree` for a different Git repository containing the pinned commit. The current Lake environment's `LEAN_PATH` supplies the compiled files.

## Verification method

1. Starting with the compiled modules for Poisson, the compactly supported divergence theorem and the trace formula, the script reuses [ReplayImports.lean](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/scripts/ReplayImports.lean) to read the import graph and private declarations. It compares the Git blob ID of each of the 1,383 upstream source files with the pinned commit.
2. It enumerates all safe declarations and compares the full `ConstantInfo` for records with the same name. Only identical duplicate theorem records are allowed. The transitive traversal includes private auxiliary lemmas and external dependencies, allowing only `propext`, `Classical.choice` and `Quot.sound`. Lean replay semantics exclude unsafe and partial records, all of which here were compiler-generated `ctorIdx._impl` and `_unsafe_rec` entries.
3. In a temporary directory the script combines [Driver.lean.in](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/scripts/ExternalReplay/Driver.lean.in) with the current toolchain's replay implementation. The only changes are the namespace, entry point name and raw heartbeat limit per declaration, replacing the unlimited budget with 35,000,000. Verification still calls Lean's `addDeclCore`. The check fails immediately if the loaded environment already contains the module to replay.
4. Only when the kernel exceeds its deterministic heartbeat limit does the script recompile the entire module from source with warnings treated as errors. It reads public, server and private data from both compiled files and compares all `ConstantInfo` by declaration name, including theorem proof terms. Any difference, missing declaration, new axiom or other compilation error stops the program. On success it continues to the next module. Final counts distinguish direct kernel replay and independent source verification.

## Saved results

The [condensed log](results.log) summarizes the actual checks on the pinned version. The initial multi-entry `leanchecker` command encountered SIGSEGV while loading. A subsequent single-process replay with no limit passed checkpoint 760. We stopped it when the next group of large proofs took excessive time and memory pressure kept increasing. Entries 761 through 1383 used bounded segmented replay. All eight modules that exceeded the limit were independently recompiled from source, and every proof term matched.

The record counts the two verification methods separately. Using bounded replay from the first entry could trigger independent source recompilation for a different number of modules. The project's own declarations are checked separately by `ReplayImports.lean --project-only` in the parent directory.
