## 1. Summary

<!-- See CONTRIBUTING.md. Run scripts/check_contribution.py --base with
the current destination ref and the reports for this head. -->

- Research topic and source:
- Affected directories:
- Main results or changes:
- Remaining work:

Every PR to main needs the [PR certificate](../docs/acceptance.md#before-merging-into-main) in the required `check` job. For mathematical changes and packages flagged by `--plan`, post each complete independent certificate for the latest PR head in its own PR comment and add one line per link below. A pending report can explain a draft only.

<!-- Paste the checker's plain Claim lines here for each main-library
deliverable. For each report add a plain line starting with Certificate:
followed by the PR comment link. Omit backticks. See docs/acceptance.md. -->

Reference the same evidence below. Mark inapplicable sections N/A.

## 2. Statement fidelity

- Source link and version:
- Theorem numbers, pages or equation numbers:
- Detailed comparison or checklist:

| Source result | Fully qualified Lean declaration | Proof status | Differences from the source |
| --- | --- | --- | --- |
| | | | |

Link the certificate comparison or an existing table if it covers these points, or give one row per main result. Distinguish proved, conditional, corrected and open statements. List only delivered main results on `Claim:` lines. When reusing analysis, link the comparison that cites the original reviewed revision.

### Author's checks

- [ ] I compared the mathematical definitions with their Lean counterparts.
- [ ] I checked explicit, implicit and typeclass assumptions against the source.
- [ ] I checked quantifier order, how constants depend on parameters, and the direction of each implication.
- [ ] I documented extra assumptions, weaker conclusions and other departures from the source.
- [ ] I distinguished complete proofs from conditional results and unresolved gaps.

**What should reviewers focus on?**

<!-- Highlight any definitions, assumptions or arguments that need independent review. -->

## 3. Build, tests and axiom audit

List each affected Lean package, including any subproject with its own Lake configuration. Link the CI job or local report for the revision tested. Mark each check as passed, failed, pending, not run or N/A.

| Package directory | Build | Tests | Axiom audit | CI job or local report |
| --- | --- | --- | --- | --- |
| | | | | |

### Coverage

Check all that apply.

- [ ] CI covers all affected packages and checks.
- [ ] I linked the exact logs matching separate package reports for checks outside CI coverage.
- [ ] I explained any failed, pending or skipped checks below.

**Local verification, if needed**

- Tested commit SHA:
- Lean version and Mathlib revision:
- Working directories and commands:
- Results, logs and any gaps in coverage:

### Proof integrity

- [ ] I tested new public results through the public entry point using the expected types.
- [ ] I ran `assert_no_sorry` or an equivalent check.
- [ ] I checked transitive axiom dependencies with `#print axioms` or an equivalent audit.
- [ ] I disclosed any additional axioms and unfinished proofs below.

The standard axioms are `propext`, `Classical.choice` and `Quot.sound`. List any others with the affected declarations and an explanation for review. Keep results that depend on `sorryAx` in draft status.

**Exceptions or incomplete proofs**

<!-- List affected declarations, or write "None". -->

## 4. Supporting material

- Research progress entry:
- Additional comparison, verification or independent review evidence, if missing above:
