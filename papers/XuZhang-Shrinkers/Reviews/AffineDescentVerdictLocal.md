# Independent assessment A · affine_review

## Initial judgment

PASS for analytic function descent along the stated submersions and arbitrary holomorphic continuous real flow descent to affine space. Checked independently before seeing any prior judgment or author report. The assessment concerns the two candidate blobs below on top of e93fb8fa7fd3fd7f8123e4ecb44b8044547a1388 in the shared tree. They were untracked at assessment time. Integration, source indexing and acceptance of a submitted head remain separate. No claim is made here on scope B.

* LeanGeometry/Geometry/Kahler/SubmersionDescent.lean, Git blob 13e2c98f8545658963bd638fa9ecba7232ab898f.
* test/LeanGeometryTests/ShrinkerSubmersionDescent.lean, Git blob 8bb15e24b3c6ff418d2bfd23ded071d701914f49.
* Sealed expectations in AffineExpectationLocal.md, SHA-256 2a92b6d8e80181c16a006ba318e805e27006fb28b6dfb6ba2f98fe546446569f. Local Xu–Zhang manuscript lines 259–303, 321–339, 540–553.

## Comparison

The inputs are analytic manifolds in complex charts, a holomorphic map with surjective complex manifold differential everywhere, and compact connected fibres where needed. Connectedness in Lean includes nonemptiness, hence surjectivity onto the indicated open set. These are available on the proper regular submersion in the application. There is no prescribed factorization, holomorphic local section, fibre invariance or prescribed downstairs motion among the inputs.

* LeanGeometry.Kahler.exists_contMDiffOn_factor_of_holomorphic_submersion handles any open subset of a complex manifold and even a complex Banach target. It only asks for compact connected fibres there. The proof uses submersion_fiber_atlas on the very fibre subtype and fiber_inclusion_chart to apply MDifferentiable.apply_eq_of_compactSpace. Local submersion sections in TauCeti's IsSubmersionAt.contMDiffAt_comp_iff supply analytic regularity. Uniqueness is correctly limited to the open set, among all factorizations. The values of a total extension off the open set are immaterial. Restricting to any smaller open gives the same factor there. This realizes the function assertion of the analytic direct image. It does not claim an algebraic direct image or a bundled isomorphism of sheaves.
* LeanGeometry.Kahler.hasAnalyticDescent_of_holomorphic_submersion supplies the pre-existing scalar analytic germ detector for the identity embedding of affine space, using surjectivity and local sections alone. By itself this detector concerns a function already given on the base. The preceding result is what supplies arbitrary functions upstairs.
* LeanGeometry.Kahler.existsUnique_descended_analytic_flow_of_submersion applies factorization to π ∘ Φ_t and then the quotient-flow theorem. Flow ℝ carries joint continuity, the addition law and the identity law. Negative time gives both inverse identities. HasHolomorphicGerm id gives genuine holomorphicity of each time map by equality on a neighborhood. The regular-value definition uses the differential above the entire fibre, in every embedded chart. Invariance is proved, and regularValues_id_eq_univ applies at the true dimension. Surjectivity suffices for uniqueness even among arbitrary equivariant flows. All dimensions here include d = 0.

The stated descent proves the smooth-base application of the §2 lemma. General singular bases, production of a polarized projective fibration, and differentiability in time of an arbitrary continuous action are outside its statement. In the shrinker application the input is already a complete gradient flow. The application client compares the descended flow with the actual given diagonal flow by uniqueness only after constructing the new witness without using equivariance.

## Checks

From LeanGeometry run ../scratch/xzcheck followed by each path below. All exited 0 with warnings fatal and autoImplicit disabled. Each of the three public declarations and both independent client theorems reported exactly propext, Classical.choice, Quot.sound through #print axioms.

1. LeanGeometry/Geometry/Kahler/SubmersionDescent.lean
2. test/LeanGeometryTests/ShrinkerSubmersionDescent.lean
3. ../scratch/AffineDescentClientLocal.lean (SHA-256 74f6a151390d124bdcf6ddfc2258fb6e200d9bb3997ef105666b5eca7caac134). The joint client starts with manifold differentiability on the open preimage and manifold differentiability of the time maps. It requires compatibility on arbitrary smaller opens, joint continuity, both group laws, both inverse laws, analytic time maps and equality of the images of complete fibres for the same projection.
4. ../scratch/AffineDescentApplicationLocal.lean (SHA-256 a49ac13393dc49c84100194b5fb62094b1cd92cdc50e2aa6574a5e9591f315d4). Starts with a complete connected Kähler shrinker and nonnegative Ricci curvature. It recovers descent on the very projection from exists_direct_image_submersion and identifies the result with the prescribed diagonal action by uniqueness.

The test file was not yet registered in test/LeanGeometryTests.lean at this snapshot. No receiver CI, global library axiom scan, or unrelated claims are certified by these local checks.

## Committed revision

PASS for A at abb1c6a0759fe409c66293aac0499cf43c1c14e3. Both recorded blobs match the committed Git tree. The registration is now present at test/LeanGeometryTests.lean line 820. The other additions to this commit are outside this review and do not change the imported declarations used here. Both independent clients were rerun at that head and exited 0 with the same standard axioms.
