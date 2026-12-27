# Retiring a Lake project

A removal changes the build graph. It does not extinguish a mathematical
obligation. Start with the [ordinary acceptance process](acceptance.md).
The deployed [policy](../scripts/retirement.py) recognizes these transitions.

| Historical scope | Live provider | Additional evidence |
| --- | --- | --- |
| `compat/openga` | `OpenGALib` in `external/openga` | Separate external report |
| `compat/qin` | `DifferentialGeometry` in `external/differential-geometry` | Separate external report |
| `papers/Tosatti-KAWA/QinBridge` | `LeanGeometry` | Named main certificates |
| `papers/Tosatti-KAWA` | `LeanGeometry` | Named main certificates |

A different successor or a new retirement rule needs a reviewed policy
change on the destination branch first. Leave the parent active until
the bridge retires. A cumulative diff may contain both transitions.
Keep all existing projects on their normal checks until retirement.

## Commit the migration record

Add one entry per former package to `docs/package-retirements.json`.
The top-level object uses repository-relative package names as keys.
Preserve earlier entries. The [temporary Git tests](../scripts/test_retirement.py)
provide complete, executable examples of the data format.

| Key | Required data |
| --- | --- |
| `source` | Full ancestral commit ID with the same historical package tree and audit inputs as the trusted predecessor |
| `destination` | The external directory from the table, or `main` |
| `modules` | Distinct replacement modules. For adapters include every maintained Lake root and all original entry points under the new prefix |
| `files` | Object keyed by every old Lean source except the Lake configuration, Python tool, patch and direct checks/review text client, with repository-relative keys. Each text client maps to a distinct registered test module. Other inputs map to replacement modules |
| `declarations` | Object mapping every public `module::declaration` in the old paper axiom table to its delivered main name. Use an empty object for an adapter |
| `tests` | Distinct `LeanGeometryTests.*` modules imported by the test driver |
| `client` | An independent `test/independent/Name.lean` file |
| `probe` | One `Replacement.Module::deliveredName` checked by the client, tests and audit |

Use the historical commit to recover licenses, source material, locks,
generators, old clients, private dependencies and verification tables.
Record the original evidence location and the reason for each move in
the review. Reviewers must compare the old and new statements, proof
dependencies, hypotheses, visibility, axiom closures and actual uses.
Include every prior client obligation and any required source replays.
Preserve explanations of any changed interface. The mapping alone cannot
prove mathematical equivalence.

At the transition, keep the standard Lake source and lock paths.
Each client and registered test starts with optional `module`, a plain import block including the
probe module, `#check deliveredName`, and an exercise beginning with
`example`, `theorem`, `lemma` or `#guard`. Use blank lines as needed.
Exercise the actual interfaces independently in the test and client.
A token probe alone cannot establish the retired result.

## Produce current evidence

The checker reads both Git trees for each comparison. It rejects missing,
partial or conflicting transitions and checks the tested merge against
the proposed replacement inputs. A retirement selects every remaining
project. The root job also builds and tests each successor with warnings
as errors, runs its standalone client and runs the base revision's
[recursive audit](../scripts/RetirementAudit.lean) on every mapped module.
The audit requires declarations in each module, including private bodies,
and allows only `propext`, `Classical.choice` and `Quot.sound`.
Once deployed, preserve the registry and the real tests and clients.
Keep checking current code and private bodies under the root and
external audits. The historical header, generated declarations and
internal dependency edges record the transfer. Routine edits use
[public contracts](architecture.md#downstream-compatibility) and the
registered applications. Rerun the four phases and issue reports for
each new transition. A missing push predecessor conservatively selects
all live projects and checks all replacements.

Use a clean trusted checkout to inspect the exact digest and arguments.
Run each command from the repository root after the usual preparation.
Use the deployed scripts and compare their bytes before local execution.

```sh
python3 -B - <<'PY'
from scripts import ci_scope, retirement
diff = ci_scope.proposed_changes(ci_scope.commit("origin/main"), ci_scope.commit("HEAD"))
for package, entry in diff.retirements.items():
    print(package, retirement.digest(entry))
    for field, command in retirement.commands(entry).items():
        print(field, " ".join(command))
PY
```

For each retiring owner submit one [package report](acceptance.md#separate-packages)
at the PR head with an extra `retirement` field equal to the printed
SHA-256 digest. It binds canonical JSON of that entry with sorted keys,
ASCII escaping and compact separators. The package is the old scope.
The four commands and their results describe the successor. For an
external provider submit its own reviewed report with those same four
commands and axiom set, its own package name and its own log. Only the
old scope carries the extra field. Each log starts with these lines.

```text
Revision <full head SHA>
Package <this report's package>
Retirement <entry digest>
```

Then record `$ <command>`, its complete output and `Exit 0` for each of
`build`, `tests`, `client` and `axioms` in order. Preserve the auditor's
per-module counts, declaration rows and summary verbatim. Supply both
logs with repeated `--log` arguments to the [local check](../scripts/check_contribution.py).
CI never follows submitted URLs or runs submitted command text.
The maintainer verifies the archived reports against the actual logs,
their digests, provenance and independent reviewers. Never sign a build
of an absent package or transfer a verdict to a different head.

For paper migrations each delivered name must have the correct local
provider in a current certificate. When the full list exceeds the PR
body budget, the line `Claim: retirement/<entry digest>` expands to all
mapped names of that paper at this head. Use the same token with
`--expect` locally. Extra targets still need individual claims. The
collector archives the records and lists expanded claims on the receipt.

## Repeatable cumulative preflight

Use a full clone. Fetch the current base and proposal, and prepare clean,
independently reviewed checkouts for the base reader and any comparison
readers. Never pass unreviewed code as a trusted reader. Only the two
revision arguments are treated strictly as data.

```sh
python3 -I scripts/preflight_pr_diff.py \
  --base origin/main --head origin/refactor/p7-upstreams \
  --trusted-base ../reviewed-main \
  --trusted-reader ../reviewed-migration --trusted-reader . \
  --evidence ../evidence-for-this-head
python3 -B scripts/stress_pr_diff.py
```

Omit `--evidence` for an explicit scope-only run. For evidence provide
`claims.txt` with one expanded target per line, `certificates/*.md` and
`packages/*.md` with matching `packages/*.log` files. Each reader sees
the same local two-parent merge in an isolated object store. The JSON
records input revisions, tree, raw selections, validated scope, omissions,
elapsed time and process memory. Any rejected reader makes the command
exit unsuccessfully. The stress command creates temporary 50,000- and
100,000-path repositories with synthetic reports. It needs no network.
Neither command issues a hosted receipt or an independent verdict.

Repeat on the final migration snapshot, after significant structural
changes, before and after project removal and before cumulative delivery.
Keep results at the exact measured revisions. Recheck after updating the
base. The PR's required check always uses the deployed certificate reader.
A PR changing that reader must also exercise its candidate directly.
