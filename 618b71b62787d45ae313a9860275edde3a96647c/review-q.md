# Independent reading of the Q-valued errata

At `f9e0bbc72accefa960668ea4ae147065924131a3` I compared the De Lellis–Spadaro and Hirsch sections of `ERRATA.md` with all 69 linked declarations in 47 Lean files, selected proof bodies, the paper index, its 47-row checklist and `docs/research-progress.md`. All 69 line links reach their intended declarations. The local bibliographic records for arXiv:0803.0060v4 and 1402.2559v1 agree on titles, authors and versions. The memoir DOI matches.

## Findings sent for revision

- (3.22) fails for the planar identity at almost every radius between 0 and 2. The outer radius 2 belongs to the separate scaling counterexample (3.41). See `DLSFrequencyExamples.lean` lines 113 and 141. `DLSHomogeneityTrace.lean` line 120 uses the outer trace on almost every direction, then all interior radii. The frequency derivative in `DLSFrequency.lean` line 40 assumes positive height throughout the open interval.
- Spell out the bounded Lipschitz set and the Sobolev bound on the sequence in the compactness statement. The subsequence of continuous representatives is common to all lower exponents. Definition 2.9 assumes Sobolev membership at p, including for the limit. The example at p = 4/3 keeps the trace and loses quadratic energy finiteness. The proper metric alternative in 2.12 still requires connectedness and Lipschitz boundary.
- For Hirsch B.4 the output support must lie in the input support. A positive coefficient depends on Q and ε alone. In B.5(ii) strict shortening requires distinct inputs with one outside the closed ball. See `HirschClustering.lean` lines 178–197 and `HirschRetraction.lean` lines 238–244.
- The paper index identifies errata §3 equation (9) as the cube estimate. The reference to item 9 alongside items 12 and 13 in the research log at line 336 does not identify a corresponding formula. Leave that attribution unresolved.

This review concerns the fit between English prose and local evidence. I used the project's source comparisons for pagination and errata attribution. I did not inspect the original PDFs, contact authors, run builds or independently audit every numbered result. This review provides no formal verification or acceptance certificate.

## Reread at `d7c2b7309c41ee22002a4c98c3f5bf69e36e0d9e`

The revised errata resolve the radius, compactness, connectedness and Hirsch qualifications. All 70 Lean line links in these sections reach the relevant declarations. For maximum precision, say explicitly that Definition 2.9 assumes that the terms and limit belong to W¹,ᵖ. The project correctly leaves the full independent source comparison open.

The six homepage links to theorem statements support the claims about existence, interval energy, the uniform Hölder exponent and singular sets. The source index, research log and Git history support Yijie Miao's contributions in #6, #14 and #16 and Hong-Rui's integration work in #15.

I recommend revising the homepage paragraph after the table. The paper's source map records selection, Almgren's embedding and retraction, and White's distance property. Those entries fall outside the 47 numbered rows. In `DLSWhiteEmbedding.lean` lines 214–219 a radius is chosen for each fixed configuration, and distance from that configuration to nearby ones is preserved. Calling this a local isometry can suggest a stronger claim about arbitrary pairs in a neighborhood. The 0.9 example should link to `QValuedUniformComparison.lean` lines 13–17. The original example exercises 5.3. For the boundary trace example, `QValuedTrace.lean` lines 86–100 gives both the datum and the comparison.

These findings concern the cited revision only. The same source and verification limits apply.

## Closing review at `8fee06a8d800ec5eff9b4ccba0cf014db77a3e7e`

The updated Q-valued homepage text and links and the Definition 2.9 trace row resolve the outstanding findings. The disk and uniform exponent examples now match 0.8 and 0.9. The source map and checklist have distinct roles, White's distance property has the correct quantifiers, and the trace statement specifies Sobolev membership of the sequence and limit. I found no remaining issue in this narrow reread. No build or new external comparison was performed.
