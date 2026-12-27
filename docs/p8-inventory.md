# P8.0 active package inventory

The [inventory reader](../scripts/p8_inventory.py) anchors the initial map to
`41b9f83f82b9b9f058e908204d0cb4e05916b116`. Both paper trees and all four
audit tables match trusted main at `a6d0c3930d7b0a6a75501775e6d28d19f2d80874`.
The [historical reader](../scripts/retirement.py) checked these ancestral
inputs separately for each owner. Keep the JSON output outside Git and the
[retirement register](package-retirements.json) unchanged while active.
The later extraction at `c38f4eb8` changes the `Compat.Rectifiable.Surface`
import from `Ilmanen1995.IntegralSurfaceVarifold` to `GMT.Rectifiable.Surface`.
Keep that delta separate when comparing against this baseline.

| Owner | Owned files | Migration inputs | Text clients | Library modules | Public rows | Private rows | Named assertions | Direct passage links |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| KAWA | 384 | 357 | 165 | 186 | 1,516 | 1,112 | 494 | 392 |
| QinBridge | 75 | 71 | 35 | 35 | 212 | 220 | 115 | 101 |
| Compat | — | — | — | 19 | 147 | 37 | 123 | — |

The last two columns count public rows with at least one match. Read
`assertions` as static `assert_no_sorry` candidates, including omitted
`KAWA.` prefixes. `mentions` also finds tokens in examples and comments.
Neither proves elaboration or provider selection. Each paper driver has
three examples and a dynamic audit. `KAWATest` contributes no declarations
and `KawaQinTests` has two private instances, recorded under `clients`.
The 200 text clients include `inspect.txt` and `edges.txt` in each project.

## Using the map

- Follow `order`, `imports`, `import_all` and `direct_users` before moving
  `modules[oldName]`. Each record gives the subject, path, owner, contributors
  from Git, evidence, projected home and declarations. `uses` includes
  direct constants from types and bodies, including external names.
  Preserve `owner` and `module::name`. The 1,728 public paper rows give
  1,716 distinct names. Ten extra rows occur inside KAWA. Both projects
  supply `KAWA.logDensityDiff.eq_1` and `KAWA.kahlerVolume.congr_simp`.
- The compiled projection reproduces all 12,164 parent and 3,102 child
  pairs in the original edge tables. `extra_parent_edges` retains 15 more
  uses outside the child filter. `ComponentTrace` reaches seven private
  `ComponentPotential` helpers in 13 edges. `NegativeMass` reaches
  `uniform_test_derivative` and `denormalized_value` in `UniformComparison`
  in the other two. Use the defining module, even when the name suggests
  another provider. The generated `restrictedData.congr_simp` with the
  parent's private prefix belongs to `KawaQin.ComponentTrace`.
- Join `passages` by ID to the [v5 source index](../papers/Tosatti-KAWA/docs/progress.tsv).
  It distinguishes the lecture's prerequisites, corrections and open scope
  from Lean dependencies. Of the 219 declaring paper modules, 188 have
  a direct index link. For the other 31, `supports` gives one shortest
  dependency path from an indexed result, skipping ambiguous providers.
  Check those supporting results separately. `LeanWorkspace.KAWA`,
  `KawaQin` and `Compat.Varifold.Density` only re-export other modules.
- Preserve [formalizer credits](../README.md#credit-and-license), the
  [upstream records](upstreams.json), [elliptic source passages](elliptic-integration.md)
  and [PaperLib conventions](paperlib-integration.md). Git authors alone
  cannot settle credit or independence. The [statement reviewer](../papers/Tosatti-KAWA/docs/IndependentReview.md)
  helped implement `ComponentPotential`, `VolumeNormalization` and
  `Disconnected`. Lemma 2.1 reaches `exists_ddC_of_connected` via
  `exists_exact_potential`. Proposition 6.4 reaches the same reduction via
  `h11ToDeRham_injective`, uses `bounded_topPower_iff_bounded_volume`
  and also reaches the private component trace glue. Require independent
  helper review before retirement.

## Reviews to commission before retirement

The [participation disclosure](../papers/Tosatti-KAWA/docs/IndependentReview.md)
matches all three modules. At P8.0 no substitute independent review covered their helpers.
The plan below concerns their five public declarations and 16 further
public consumers. Keep the earlier credit and disclosure.

- At P8.2 start the review of Tosatti v5 p. 4 before moving
  `ComponentPotential`. Follow the private restriction and gluing steps,
  the connected reduction, and their P8.3 uses in `Potential`, including
  dimension zero, uniqueness and the real cohomology injection. Check both
  `Disconnected` witnesses and the connectedness correction separately.
- At P8.3 commission the review of pp. 78–79 and the class convention.
  Include the private parent calls in `ComponentTrace`, the centered
  Poisson argument, ray rigidity, both volume implications, the Chern
  criterion, the factorial and uniform bounds in `VolumeNormalization`,
  and the other trace consumers. Reconcile the two reviews at the
  cohomology injection.

Give each [independent reviewer](acceptance.md#independent-source-review)
the source and task first. Withhold this analysis and the candidate until
expectations are recorded. Require judgments on the implementations and
actual clients before sharing earlier verdicts. The
[review decisions](../roadmap/p8-results.md#p83-independent-source-decisions)
now cover these 21 responsibilities. Recheck any subsequent change
to the statements, helpers or clients.

## Maintaining the plan

`papers[owner]` maps every old input to a proposed destination and every
public row to its existing name. The script groups geometry, analysis,
flow and conversions by subject. Revise `destination` and split mixed
modules by declaration before porting. For Compat, use the [actual P8.1 split](architecture.md#mathematical-comparisons)
in place of the proposed homes. The six PDE entries have six analysis and
two comparison implementations. All 19 original entries still forward.
To recover each current provider, compare public exports at `1708970c`
and `6fbf1b07` with the [public reader](public-interface.md). For each of
the 147 public rows look up the name in `changes` and confirm the old module in `before`.
Read the unique owner in `after`, including for generated equations whose
provider may differ from that of the underlying definition. The
[stage report](../roadmap/p8-results.md#p81--subject-results-and-comparisons)
explains type fingerprints and the one change to a legacy entry's exports.
The [actual lecture providers](kawa-imports.md#trace-an-old-import)
include a real model comparison and three theorem transfers. The original
aggregate imports the full lectures. Its audit anchor is a declaring
module, separate from that aggregate. The proposed modules anchoring drivers, scripts and aggregates only identify
where to exercise them. Port the tools and their own checks separately.

Use one distinct registered test per text client. The two proposed independent
clients probe `exists_ddC_of_connected` and
`bounded_topPower_iff_deRham_firstChern_zero` respectively. Each replacement
test and independent client must import its owner's probe module, check the
name and exercise the interface with its own inputs. The [lecture clients](../test/LeanGeometryTests/Kahler/Lecture/)
and their [standalone consumer](../test/independent/KahlerLecture.lean)
are now registered in the main project. Both old owners remain active.
These tests do not certify retirement. Recheck the [full policy](package-retirement.md)
and fresh outputs after splits and before either retirement.

### Auxiliary targets found in the parent

The old parent has 1,506 distinct public names. Direct calls from the
certificate generator at `a6d0c393` and `7e71fa87` agree. Strict probes
for the 1,120 ordinary names passed and reproduced the provider and axiom
sets. Another **386** names in 56 providers match the pinned Mathlib
`auxLemma` linter. They include 384 proof helpers and two size functions.
For example, `KAWA.holderCusp._proof_1` is exported, but using that
unstable name in a literal `#print sig` makes Lean reject the client with
warnings as errors. The 187 direct entry checks inspected the generated
names as compiled records and ran their strict signature and placeholder
checks programmatically. They did not issue certificates.

Carry this finding to P8.4. Before retiring a project, require a distinct
and verifiable target for each historical name, the exact corresponding
type, proof or value and axioms, and an actual passing client from the
trusted generator. Recount after the child integration. Keep the old
owners active until the full map passes. Disabling warnings, dropping
generated rows or submitting the programmatic diagnostic as a certificate
would lose a required check.

### Auxiliary targets in the integrated child

The strict build at `9b4128b7` has 213 physical public rows in
46 declaring modules plus the aggregate import. Testing all names
through each direct provider and through the aggregate gave 426
probes. The literal clients failed for nine providers and the aggregate
because 32 names match the same auxiliary linter. Programmatic
inspection confirmed every signature and placeholder check. Keep
the literal failures and check the exact mapping of the 212 original
public rows before retirement. The additional congruence theorem
has no separate historical obligation in the child.

## Reproducing the baseline

Use a full clone and clean, previously built projects at the source above,
with KAWA built and tested before QinBridge. Follow the [public export](public-interface.md)
instructions to put the snapshot in `$out/base.gz`. Set `out` to an absolute
directory outside both trees and `reader` to the checkout containing this
guide. Run the commands below at the baseline root in Bash. The original
Compat query and export used `31f1121c87608eaa335561a5da3ee15fdffa3f3a`
with identical library, external sources and build inputs. The paper
checks started at `41b9f83f` and `1e9c2832` respectively with identical
package trees. Verify build provenance separately. The reader cannot
authenticate supplied dumps or turn an earlier run into a new certificate.

```sh
set -euo pipefail
sed -n '/^```lean$/,/^```$/p' "$reader/docs/p8-inventory.md" | sed '1d;$d' > "$out/Inspect.lean"
capture_p8_modules() {
  local tag=$1
  shift
  git ls-files -- "$@" | sed 's|/|.|g;s|\.lean$||' > "$out/$tag-modules"
  mapfile -t names < "$out/$tag-modules"
  lake --no-build env lean -j1 -DwarningAsError=true --run "$out/Inspect.lean" "${names[@]}" > "$out/$tag.jsonl"
}
capture_p8_modules compat 'LeanGeometry/Compat/*.lean'
(cd papers/Tosatti-KAWA && capture_p8_modules kawa 'LeanWorkspace/*.lean' KAWANegative.lean KAWATest.lean)
(cd papers/Tosatti-KAWA/QinBridge && capture_p8_modules qin 'KawaQin/*.lean' KawaQin.lean KawaQinTests.lean)
python3 -B "$reader/scripts/test_p8_inventory.py"
python3 -B "$reader/scripts/p8_inventory.py" "$out/base.gz" "$out"/{compat,kawa,qin}.jsonl > "$out/inventory.json"
```

The query uses the same private import level and constant traversal as
[RetirementAudit](../scripts/RetirementAudit.lean), including empty entries.

```lean
import Lean

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let imports := args.toArray.map fun mod => ({module := mod.toName} : Import)
  let env ← importModules imports {} (level := .private) (leakEnv := true)
  for arg in args do
    let mod := arg.toName
    let some idx := env.getModuleIdx? mod | throw (IO.userError s!"Missing module {mod}")
    let data := env.header.moduleData[idx.toNat]!
    unless data.constNames.size == data.constants.size do
      throw (IO.userError s!"Incomplete records for {mod}")
    let mut decls := #[]
    for ci in data.constants do
      let deps := ci.getUsedConstantsAsSet.toList.map Name.toString
      decls := decls.push <| Json.arr #[toJson ci.name.toString, toJson (isPrivateName ci.name),
        toJson deps]
    IO.println (Json.arr #[toJson arg, Json.arr decls]).compress
```
