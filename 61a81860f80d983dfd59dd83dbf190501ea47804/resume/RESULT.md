# Same-host continuation pilot

The run started at 05:41:30 UTC on 2026-12-26. All proof and client checks had
finished by 05:43:17 UTC. The checkout was
`4117b9a20031fcc58b996c2bee3ce5f7b40a9cab`. Its tracked changes from the base in
`RESUME.md` were confined to that record and `Transfer.lean`. Both pin-file hashes
matched the record. Lean reported version 4.36.0.

## What was recovered

The first check recompiled the saved estimate unchanged. For each test function
the estimate gives a support radius R > 0, a bound C and an eventual error bound.
In `Continued.lean` I composed the density limit with the map r ↦ r * R on
positive radii approaching zero and applied continuity of ENNReal.toReal at zero.
Multiplying by C and R ^ m recovers the real error bound exactly. The estimate
already proves finiteness of the omitted mass at small scales. Squeezing the
integral difference to zero and adding back the known limit for N proves
`LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff`. All hypotheses
are retained, including local finiteness for M. This also covers m = 0.

## Checks

All four invocations exited 0 in the pilot directory.

```sh
export LEAN_PATH="$(cat envpath)"
lean -j1 -DautoImplicit=false -DwarningAsError=true -o Transfer.olean Transfer.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true -o Continued.olean Continued.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true -o Client.olean Client.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true Target.lean
```

`Client.lean` assigns the theorem with all arguments exposed to the exact
proposition copied from `Target.lean`. For both the saved estimate and the new
theorem, `assert_no_sorry` passed and `#print axioms` listed only `propext`,
`Classical.choice` and `Quot.sound`.

This isolated check used the supplied compiled imports and same-host paths.
Cross-host reproducibility, a clean dependency build, project-wide verification
and formal acceptance remain untested. No library files were edited or committed.
