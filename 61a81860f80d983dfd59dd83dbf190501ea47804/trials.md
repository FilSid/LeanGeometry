# Research trials on 2026-12-26

Three researchers started with separate contexts on a common machine.
A reviewer independent of each author checked the exact statement, proof
and client. All used Lean 4.36.0. All passed within the stated scope.
The trial files are outside the source library. They are reusable research
examples and do not issue any formal acceptance verdict.

| Trial | Through strict client | Independent review | Result |
| --- | ---: | ---: | --- |
| [Restricting a strong tangent](subset-trial/RESULT.md) | 98 s | [57 s](subset-trial/REVIEW.md) | The pointwise cone condition descends to subsets. Excluding a null set gives countable surface rectifiability on a measurable subset of a carrier with strong tangents almost everywhere. |
| [Surface first variation](bridge-trial/RESULT.md) | 145 s | [47 s](bridge-trial/REVIEW.md) | Change the plane coordinate by the projection equivalence. Cyclicity of trace and change of variables identify both variations. On the whole space the general stationary predicate also needs finiteness on compact sets. |
| [Unit tangent transfer](resume/RESULT.md) | 107 s | [Checked separately](resume/REVIEW.md), time unmeasured | From the historical checked estimate, prove the missing limit and enlargement statement without extra hypotheses. This problem already has a published solution. |

The first two times run from assignment start to the separate client,
including retries. Their clocks overlap. Elapsed time to completion of
independent review, including report drafting and queue time, was 220 s
(05:49:17 to 05:52:57 UTC) and 275 s (05:49:10 to 05:53:45 UTC).
The third time starts after preparing the prefix. It includes rechecking
the saved estimate. Setup, formal acceptance and integration costs were
outside this measurement. A single observation per task on a busy shared
machine cannot establish a general speedup.

### Rechecking proofs under both layouts

For the first two tasks [the timed script](timing.py) launched a fresh
single-threaded Lean process on each attempt. Only the import lines were
changed between `6230611` and `61a8186`. All sixteen runs passed. The
[raw durations](timing.tsv) use a monotonic clock, alternating the order
in blocks. QinBridge was building in parallel. Medians for four runs
per version, rounded to hundredths, were 1.86 s and 1.50 s for the subset
proof and 2.29 s and 1.79 s for the comparison. These times include process
startup, importing prebuilt modules and elaborating the same source. They
exclude building dependencies, discovering the proof, client checking and
review. In particular, these numbers do not measure total research time.

To repeat, prepare both revisions with the locked dependencies in different
directories. Obtain each absolute search path with `lake env printenv LEAN_PATH`
from its checkout. In the commands below `e` is this directory and `work`
is a fresh absolute temporary directory. Use the updated source as the
working directory. Replace old workspace paths in the trial logs accordingly.

```bash
set -eu
(cd "$old" && lake env printenv LEAN_PATH) > "$work/old.path"
lake env printenv LEAN_PATH > "$work/new.path"
python3 "$e/timing.py" "$work/old.path" "$work/new.path"
for trial in subset-trial bridge-trial; do
  cd "$new"
  d="$work/$trial"
  mkdir "$d"
  cp "$e/$trial/"{Trial,Client}.lean "$d"
  lake env lean -j1 -DautoImplicit=false -DwarningAsError=true -R "$d" -o "$d/Trial.olean" "$d/Trial.lean"
  LEAN_PATH="$d:$(cat "$work/new.path")" lean -j1 -DautoImplicit=false -DwarningAsError=true -R "$d" "$d/Client.lean"
done
```

### Checkpoint recovery

The [recovery log](resume/recovery.log) records the archived Git bundle,
parent checks, pin hashes, saved estimate and target. A trailing space
after the bundle prerequisite hash was trimmed. The historical
checkpoint was staged in a fresh repository with only its own history.
We reused pinned dependency artifacts on the same host. No modern
LeanGeometry library objects were on that researcher's search path.
No physical or operating system boundary isolated the trials.

For replay, follow the [original staging instructions](../f64c56c75e61dfc8f7d93c225814347c4bb7e6a3/README.md).
Use `dd0a3ff9f3a15ac7e389c6ecf06b932ae013e105` as the descendant
for the baseline ancestry check if the old development branch has gone.
Use the archived [bundle](../pilot/record/16333b.bundle) and
[target](../pilot/harness/Target.lean). In the prepared prefix, save
`lake env printenv LEAN_PATH` with the absolute prefix appended as the
last colon-separated entry in `envpath`. Copy the target, `Continued.lean`
and `Client.lean` into the prefix and run [the checks](resume/RESULT.md).

For a blind continuation, withhold solutions and later history entirely.
A separate coordinator export, `LeanGeometry-recovery.tar.gz`, SHA-256
`8d0013b00c651bdcb8541cbe2fb0c4957c1197eeed729d00ad1860bd450bbb9b`,
contains the self-contained historical checkpoint bundle, target, instructions
and checksums. An empty-directory clone, full strict Git object check and
commit checks passed. This exercise still requires a genuinely different host.
