# R-SZ0 · Reconciliation for SZ0–SZ2

**Local mathematical verdict PASS** for the specified intermediate results through `c71d5c0cb8537b3b859c7a144407a56dcd7a3831`. **Full delivery NOT READY** on this evidence. Max, independent reviewer, no implementation participation. I read prior assessments and project status only after preserving the independent expectation and four initial judgments. The three source edition hashes and those five records remain unchanged.

| Batch | Reviewed commit | Library modules / tests | Strict build jobs | Audited declarations (private) |
|---|---|---:|---:|---:|
| SZ0 | `39344ee76953085d1ed57c854d5a8cb8e6bc3447` | 2 / 2 | 11289 | 8 (5) |
| SZ1 | `bd76ff61be34f1fa5212bad8d47636ab78b7742a` | 2 / 2 | 12551 | 8 (0) |
| SZ2 | `c71d5c0cb8537b3b859c7a144407a56dcd7a3831` | 4 / 4 | 11367 | 68 (46) |

I verified consecutive parents from `47237b41`, reproduced the ingredient digest, matched the Scalar, Cover and Flow SHA-256 rows to committed bytes and checked the test registry. All 18 library files and 14 tests including the ingredients and supplement below agree at the final pin. The only other changes were eight test imports. My strict clients and test results are detailed in the initial records. I checked the lead’s `s0,s1,s2` target lists, build and audit logs against these changes. The targeted builds passed. `LibraryAxioms.lean --external` followed dependencies of all 84 declarations in the eight new library modules, including 51 private, reporting only `Quot.sound`, `Classical.choice` and `propext`. The logs carry no revision hashes. This is lead-supplied build evidence, with no independent clean rebuild or CI claim.

## Reconciliation

* **SZ0.** GrowthReviewLocal and SmoothReconciliationLocal agree on connectedness, the Hamilton shift and the factor two. The earlier properness client obtained the scalar sign from Ricci semipositivity. The new weighted distance and cutoff argument supplies both real and complex signs directly, at all positive scales, including dimension zero. This resolves the ingredient review’s outstanding cutoff step for XZ Lemma 2.2 in the connected Kähler case. The explicit preconnectedness premise remains. The full Riemannian lemma is outside scope.
* **SZ1.** The sign gives properness, boundedness below, compact sublevels and, by lifting, a finite universal cover and finite fundamental group. TopologyVerdictLocal and TopologyEquationVerdictLocal correctly distinguished the sign-free compact obstruction from the older global result requiring Ricci semipositivity. Here the whole cover of a compact base is compact. The weighted Dirac obstruction proves simple connectivity of that base before splitting. This differs from SZ p. 12’s Fano citation and leaves compact projectivity and ampleness unproved in this scope.
* **SZ2.** Both actual flows exist for all real times without a Ricci sign. The rotated flow has compact connected abelian isometry closure preserving the original potential. I also inspected `HolomorphicSmallSubgroup` and ran its registered test with `../scratch/xzcheck` successfully. Holomorphy passes to the closure in charts. Schwarz gives the displacement bound \(d(g)\le 2d(g^2)/3\) on a smaller ball. The bounded subgroup supremum vanishes, then analytic continuation and faithfulness exclude small subgroups on connected X. This supplies no Lie identification by itself.

SourceOrderCurrentLocal’s proof-order objection still applies to the earlier splitting route. These three batches establish prerequisites without prior splitting. They do not deliver the polarized Fano fibration, general noncompact simple connectivity, descent in XZ Lemma 2.6, or the four requested XZ conclusions in manuscript order. No freeze or author confirmation is implied.
