# Review of six earlier main-library scopes and Starter

The original independent reviews are in the P6 evidence snapshot for
`0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b`. The new judgments cover
`f919e7f61f1fae4f7d07147ffc618a57dd9202ae` only. The six main records
retain the 15 names and their defining modules. The count includes ten
entries in the 101-name inventory and five additional ownership or reuse
checks. The separate Starter judgment needs the matching package fields
and log. Formal issuance belongs to the lead's batch.

The seven historical clients under `clients/` were replayed without
source changes. Their original paths in `P6-accept-sources.zip` become
filenames here by replacing the directory separator with a hyphen, except
that `starter-independent/client.lean` becomes `starter.lean`.
Two additional clients check the present caller boundaries.

- `boundary.lean` checks the original finite-dimensional and new integer
  targets for the cover equivalence. It tests restriction before and after
  plane projection and orthogonal curvature under both sets of hypotheses.
- `plane-specialize.lean` passes the vanishing unit plane to PaperLib
  at the last endpoint. Its impossibility claim for the opposite jump
  uses the local predicate.

For portable replay use the exact source revision with verified pinned
dependencies, rebuilt local outputs and an already built downstream
Starter project. Set `D` to the absolute path of this directory and run
from the source root. Each invocation reads a separate Lean module.

```sh
set -eu
test "$(git rev-parse HEAD)" = f919e7f61f1fae4f7d07147ffc618a57dd9202ae
export LEAN_NUM_THREADS=1
for f in "$D"/clients/*.lean; do
  case "$f" in
    */starter.lean) (cd examples/starter && lake env lean -DautoImplicit=false -DwarningAsError=true --stdin < "$f") ;;
    *) lake env lean -DautoImplicit=false -DwarningAsError=true --stdin < "$f" ;;
  esac
done
```

The recorded run used the clean library build's Lean path directly for
the main clients and downstream Lake for Starter. See `replay.log`,
`boundary.log` and per-client output in `checks/`. Successful examples
without print commands leave empty individual logs. `check.log` records
the archive, Git and Starter consistency checks. It also matches the
historical Brakke chapter against its original digest. The chapter itself
must be obtained from the pinned GMT-stack source. Paths in historical
helper scripts describe the original review machine.
