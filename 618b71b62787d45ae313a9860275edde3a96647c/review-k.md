# Independent reading of the KAWA errata and Qin pins

I reviewed `ERRATA.md` lines 86–127 and the pin paragraph of `docs/qin-integration.md` at LeanGeometry `f9e0bbc72accefa960668ea4ae147065924131a3`. This is a source review. It confers no acceptance or author endorsement.

## Evidence and attribution

I compared the prose with `papers/Tosatti-KAWA/docs/{Errata.md,progress.tsv,IndependentReview.md,NewResults.md,Verification.md}`, the cited Lean declarations and proofs, the axiom tables and selected clients in both `checks/` directories. I counted 15 original conclusions, one convention-sensitive correction, 17 partial and 19 outstanding among the 52 numbered theorem, lemma, corollary and proposition rows. Commit `887c921` credits YijieMiao for contributing the formalization and records.

The stored arXiv metadata for 1508.04823 confirms Tosatti, v5, 23 May 2019 and DOI 10.5802/afst.1571. Its mention of typos does not identify these passages. The project cites an unversioned 1302.6545 by Tosatti, Weinkove and Yang. The available metadata ends at v2. The project puts Lemma 9.1 on pp. 42–43 and the (9.5) argument on p. 43. The index should use that range and retain project attribution. I did not independently retrieve either paper or check later revisions or correspondence.

## Findings sent for correction

* For Theorem 5.23, integer changes of lift bound every squared distance by $2a^2$. The quotient collapses to a point and fails to converge to the base circle in Gromov–Hausdorff distance. Cite `LengthComparison.lean:88` and `checks/Collapse.txt`. `FlatGeometry.lean:68` gives the local formula. The fixed smooth bundle, metric descent and identification of distances remain to be connected in Lean. The argument on paper contradicts the general bundle claim. Applying the repaired criterion to the flow needs extra estimates.
* For Lemma 2.1 cite `QinBridge/KawaQin/Disconnected.lean:52` for two points. Line 119 treats disjoint copies. `Potential.lean:45–72` and `QinBridge/checks/PoissonPublic.txt` distinguish componentwise uniqueness from global uniqueness for a fixed exact form on a compact Kähler manifold. The latter is equivalent to preconnectedness, allowing the empty case. Cite `KahlerClass.lean:94` for cone disjointness and `Boundary.lean:12` for the point.
* `BarrierHessian.lean:67` gives the uniform half bound. Line 52 gives the affine bound. `WedgeSpectrum.lean:38–61` gives the symmetric polynomial bound and the spectrum example. The vertical block example and the dimension-dependent matrix convergence estimate give local algebraic results. They leave the flow estimates open in the project.
* `ShiftJets.lean:489` gives convergence of shifted trial residuals in chart Hölder norms for a trial potential chosen per order. The comparison with geometric norms and short-time existence remain unproved here. `CanonicalGrowth.lean:59` rules out every positive integer exponent at zero. `NumericalDimension.lean:139,153` characterizes the two repaired volume bounds by numerical dimension for a given immortal flow on a nonempty compact Kähler manifold. The Kodaira dimension identification is separate.
* Root and bridge Lake files and manifests agree with the two distinct Qin pins `13c41a6` and `260d78b`. The local root dependency is version 0.1.5 with Lean 4.35.0-rc3. The pre-existing historical 4.35.0 probe should extract its toolchain from `dec193a9` alongside the manifest, since the live root uses 4.36.0.

No build, test execution, kernel replay or independent full-paper comparison was performed in this review.

## Follow-up at `d7c2b7309c41ee22002a4c98c3f5bf69e36e0d9e`

The revised KAWA passages and Qin pins are supported by the local evidence. The index now points to the relevant proofs and pp. 42–43, distinguishes quotient collapse from the remaining formalization and describes the conditional flow applications. The historical Qin probe retrieves both files from `dec193a9`.

The homepage matches `FlowUniqueness.lean:49`, `KAWANegative.lean:378`, `Potential.lean:45` and `CalabiYau.lean:69`, including the given-flow assumption in Proposition 6.4. I checked the public imports and clients, including `review/negative-exports.txt`. The three integrated source hash prefixes in `IndependentReview.md` match. Credits agree with the Git history, `.mailmap` and prior license wording. The verification summary agrees with `docs/acceptance.md`. The linked statement review covers 2.1 and 6.4 and carries no author sign-off.

I traced the seven getting-started declarations through public imports and checked the Gaussian example against the source. The full build also needs `python3` for the compatibility generators. The sparse checkout script uses `tomllib` from Python 3.11+. Saving the variant separately would preserve the original exercise. These are setup suggestions. I did not run the commands, audit third-party licenses independently or obtain fresh upstream records.

## Final check at `618b71b62787d45ae313a9860275edde3a96647c`

The revised Lemma 2.1 correctly fixes the exact form, allows a separate global constant for each pair of potentials and identifies preconnectedness as the precise condition for this uniqueness property. The README resolves both setup suggestions by keeping the variant in a separate file and specifying Python 3.11 or newer for the full setup scripts.
