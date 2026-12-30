# R-SZ27 — closing review of the smooth claims

This supplement covers SZ47 a45ea9db, SZ50 839646f1, SZ53 cc16856a and SZ54 f2eee92a at `f2eee92afa0d4cf68214a069b37f5dab66906264`. It preserves [the earlier review](R-SZ27-Reconciliation.md) and [the first judgment on these files](R-SZ27-SmoothInitial.md). The original expectation covers the smooth part of (3.4). SZ53 is a [supplementary local check](R-SZ27-AdditionalExpectation.md) with knowledge of the earlier chart and variation results.

## Review against the target

* The registered SZ47 client starts with equality of two projections in the actual orbit space. It obtains a biholomorphic change and equality of reduced two-forms on that germ. Both lifts can be off center. Phase terms are removed by the Hamiltonian level condition.
* SZ50 uses the actual graded dimensions m+1 and m and the actual reduced pairing. Its determinant correction is log of the real squared gradient length minus f, with the factor 2 in the vertical block contributing a constant to log density. For scale a the reduced Ricci form is a times the reduced form minus at times its level derivative plus localDDC of the correction. The height formula holds on all of U. The formula using the actual derivative is on a neighborhood of 0 in the uniformizing chart around an arbitrary orbit.
* SZ53 checks holomorphic nonzero factors on overlaps with the standard character on stabilizers. The squared frame metric exp(−2y) gives real curvature 2 localDDC y and this equals the level derivative near the chart center. KAWA localDDC already incorporates the factor 1/2 in the real dC convention. In the source's imaginary curvature convention the derivative is multiplied by −i. The registered client checks the derivative on common representatives centered over the same orbit.
* SZ54 descends the correction to a single continuous function on the ordinary orbit quotient. Its composite with each projection is smooth on U, including points with isotropy. The only change in ShrinkerFixedComponent is a docstring and public visibility of gradient_smul.

These results are local smooth statements. They do not assert a global orbifold line bundle or its algebraic descent, a coarse Ricci current, the divisor coefficient, (3.16) or the global endpoints. Branch and current reviews are outside this supplement.

## Evidence

The corresponding versions.tsv files in the R-SZ27-overlaps and R-SZ27-smooth series give the exact commit IDs and blobs. I checked all 13 blobs against the final revision and checked test registration. Serial `../scratch/xzcheck` passed for the 9 production modules and 4 registered tests with 48 assert_no_sorry calls. Independent LibraryAxioms --external traversal found 30 declarations including 15 private in SZ47 and 116 including 51 private for the other three items. Only Quot.sound, Classical.choice and propext appeared. The replay.log and axioms.log files agree with the four sNN.lib, sNN.tests, sNN.build and sNN.audit records. These are local checks against built dependencies.

An independent strict client `R-SZ27-Smooth.lean` passed. I specified the transverse domain Fin m → ℂ in the localDDC lambdas after implicit elaboration chose a syntactically different dimension (m+1−1) in the first probe. This annotation concerns the probe only. Starting from one scale-one shrinker, the client obtains the same faithful action and Hamiltonian, a nonempty interval of connected regular levels, and for every regular level one continuous function R with the stated formula on every representative. At each orbit the positive matrix, smooth pullback of R, curvature derivative and exact Ricci equation with coefficients 1 and −t are verified together. The left side is explicitly minus localDDC of the logarithm of the real determinant.

**PASS** for the specified local claims. This concludes the current review. No implementation changes, clean build, repository-wide certification or freeze are claimed.
