# R-SZ27 — local decision through dad87358

**PASS** for the specified scope at `dad87358e70ba96aef982806daf3d2642e092d27`. This covers SZ27–30, SZ32–46 and SZ48. The [first expectation](R-SZ27-Expectation.md), [initial decision](R-SZ27-Initial.md) and [extension](R-SZ27-Extension.md) are preserved. I contributed only independent review probes and records.

## Comparison and disposition

I compared the first judgment to the SZ12 supplement at ad037c1b, the current roadmap through SZ40, the available SZ33, SZ38 and SZ45 handoff notes, their registered callers and the integrator's build/test/axiom records. In particular the primitive *ray* can be chosen arbitrarily near ξ, but the existential regular circle uses the unrestricted neighborhood. The uniform small positive interval is enough for the p. 12 use. There is no dependence on preliminary splitting or the desired fibration. I found no conflicting prior verdict on these local results.

The first judgment left the following items to check. The additions resolve them to the extent specified here.

1. **Changes of chart.** SZ41 produces the triangular holomorphic change in ambient coordinates. SZ42 identifies on the same germ the actual quotient projections, height shift, real phases and point stabilizers, with an equivariant biholomorphic lift. The charts can overlap away from both centers. These are local compatibility data.
2. **Same metric and coordinates.** SZ44 converts the actual box to first-coordinate notation, with an invertible holomorphic differential and the correct generator throughout its open domain. SZ45 supplies tangency and the determinant using the original real squared gradient q. These fill the standing coordinate and tangent inputs of SZ33 and SZ34. The diagonal coefficient is q/2. This agrees with the handoff and the KAWA normalization.
3. **Variation.** SZ43 and SZ48 identify the actual derivative of the pulled-back form with 2 localDDC y, jointly near (t,0), using (3.2), the preserved f and one fixed u. The source normalization a=1 is a direct specialization of the positive scale. The smooth Ricci identity itself still requires the combination described in the extension.
4. **Ramification.** SZ46 gives the normal power model for the pointwise fixing subgroup, with exponent the generic order of SZ40. To identify its quotient with a neighborhood in the original orbit quotient, one still has to localize at a generic lift to exclude additional movers. The local branch order and the source's printed codimension discrepancy are unchanged.

## Reproduction

The scratch records below are relative to `../scratch/sz02/` from the LeanGeometry root. I verified the designated git object for each of the 54 production and test files and checked registration of the tests. The module lists in the individual sNN.lib/tests records matched the supplied revisions. Their build logs end successfully and their axiom counts agree with the independent traversal.

- `R-SZ27-phase1-versions.tsv` records the full commit and expected and actual blob IDs, and `R-SZ27-comparison.tsv` gives scope by item. I ran `../scratch/xzcheck <path>` once per file serially. All **31 production files and 23 registered tests** passed, including **138** explicit assert_no_sorry calls. See `R-SZ27-phase1-replay.log`.
- My separate `../scratch/xzcheck --run test/independent/LibraryAxioms.lean --external` on the 31 named modules reported **459 declarations, 207 private**. Only Quot.sound, Classical.choice and propext occurred. See `R-SZ27-phase1-axioms.log`. This is the full count for this scope. The preliminary 25-module traversal and separate public-name checks overlap it and must not be added.
- I ran `../scratch/xzcheck` on each of `R-SZ27-Client.lean`, `R-SZ27-Pullback.lean`, `R-SZ27-Branch.lean`, `R-SZ27-Audit.lean`, `R-SZ27-Transition.lean` and `R-SZ27-Family.lean`. The transition client starts from equality in the orbit quotient. The family client starts at scale 1 with one shrinker and obtains the same matrix, gradient factor, graph, positive form on U and variation germ for every regular orbit. It checks the overlap and normal exponent in the same representations. Evaluating the twice pulled-back alternating form on a pair of vectors required the explicit TauCeti vector-pair evaluation lemma in this client. No library fix was needed. All final probes passed with warnings treated as errors.

These are independent local checks using the available built dependencies. They do not certify a clean build, repository-wide CI, author approval or a frozen claim. They exclude SZ47, SZ50 and later submissions, a global analytic or algebraic quotient, the associated line bundle, cone angle, klt, the coarse Ricci current (3.4), (3.16) and both global endpoints 3.1 and 3.10.
