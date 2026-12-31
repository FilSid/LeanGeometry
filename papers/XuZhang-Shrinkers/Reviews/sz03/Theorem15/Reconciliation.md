# Reconciliation of Theorem 1.5

Stage 3, R-XZ03-Theorem15. This follows [Expectation.md](Expectation.md) and [Initial.md](Initial.md). Their SHA-256 digests remain `a92db1000001f7f058045fcf3cdade388faa124a534eee85279ba703a3d86811` and `fed091527181808f201bcc20e463e96ea8cbf0421dad84cdd03a723e00486af1`. Only at this stage did I open the earlier review and pause files. My platform profile contained the historical generality hint disclosed at stage 1. This limits any claim of strict blindness. I did not write, repair or integrate the candidate or helpers.

## Decisions

- **Mathematical statement — PASS in the documented geometric presentation and pluripotential conventions.** The positive-dimensional and point theorems together meet the source statement for the given polarized cone, current and action. The older reviewers' conclusions about that scope stand. The independent strict client (`../scratch/R-XZ03-Theorem15/Client.lean`) and log (`../scratch/R-XZ03-Theorem15/Client.log`) from stage 2 check the actual radial metric expression, identification of the puncture, common flow and section, and ambient measure equality evaluated on arbitrary sets, plus the point case. No additional curvature, completeness, rationality or isolated-singularity condition was found.
- **Strict Xu–Zhang proof and dependency order — NOT READY.** The implementation proves a different weighted rigidity argument. This objection survives the previous favorable statement reviews. The strongest discrepancy is inside XZ Lemma 4.5, lines 1101–1195, and already affects how the earlier lemmas are used. Replaying the existing successful clients does not settle that requirement.
- **Delivery and freeze — pending.** These decisions do not authorize a freeze or publication. An unqualified blind-review claim, author confirmation and acceptance of any changed endpoint would each need their own evidence.

## Comparison and revision

I read the working copy of `papers/XuZhang-Shrinkers/Review.md` under “Theorem 1.5 at e7c2ab90” (lines 392–408), its earlier comparison (274–309, 324–367) and the statement reuse at 662–665. The heading names the checked revision. The five linked local records were added later and are absent in the Git tree of e7c2ab90. I used their current copies in `Reviews/`. I also checked the earlier Git version of Review.md at e7c2ab90, LocalPause.md 232–244 and 280–294, and ReductionPause.md 259–295 and 343–354.

- ConeReviewExpectationLocal.md and ConeReviewSourceCriterionLocal.md use exactly the same manuscript digest and require both the given regular metric with its radial chart and the global equation for one canonical measure. This agrees with my stage 1 target. Neither document says that the alternative derivation of the estimates is the printed proof.
- ConeFirstLocal.md 22–29, 33–65 and ConeBindersLocal.md distinguish analytic realization and equivariant Cartier identification from later proof results. I agree. The immersion condition is equivalent to the chart lift. The action and the module data encode the prescribed polarization and anticanonical power, with no special section supplied. The proof derives its eigenframe, flow, gradient integrability, bounds, weak product identities and volume proportionality. The earlier concerns about such inputs in intermediate theorems do not create additional endpoint hypotheses. The affine analytic and tensor realizations must be presented by the caller. There is no independent conversion theorem from an abstract scheme and sheaf formulation of the input.
- ConeVerdictLocal.md 11–21 gives the mathematical interpretation of the psh and volume conventions and explicitly limits the corresponding Lean claim. I agree that the continuous upper extension of the strictly psh regular potential together with the ambient current tests gives the intended criterion in this setting. The non-pluripolar product uses strict superlevels and extends the regular measure by zero. It agrees with the regular determinant, is locally finite and has no arbitrary singular mass. The earlier verdict cites Li and Xia for this interpretation. I reviewed its reasoning and the actual definitions, without independently reopening those external papers. No Lean equivalence to a separate ambient-disc definition or a recursively constructed Bedford–Taylor wedge is claimed or required merely to state the theorem in the documented convention. No metric completion or construction of an abstract analytification was requested in the source conclusion.
- The previous verification of the two different cutoff arguments is relevant. The projection cutoff for ambient coefficient tests can support the final current identity. The homogeneous drift cutoff supplies a usable regular integration argument. Neither yields the printed sequence of lemmas by its existence alone. The older reviews explicitly focus on the mathematical statement and conventions. LocalPause and ReductionPause preserve them and defer final acceptance. They supply no permission to disregard the current strict method requirement.
- I compared the 192 paths from `../scratch/xz03/cone.lib` between e7c2ab90d18342ce71e4627095836f8ce318d398 and the stage 2 revision 958e2ebbc86af11be5ca0967b05ef1c852c20c03, with the two endpoint tests, ShrinkerTransition and the three other assigned unit tests, lean-toolchain, lakefile.toml and lake-manifest.json. Only Geometry/Kahler/Hamilton.lean changed. Its lines 156–188 extract a local constancy theorem, then recover the same hamilton_identity on a preconnected space. This explains the extra declaration in the new 2,323-declaration audit compared with the earlier 2,322. The two endpoint blobs and ConeTransition match ConeFirstLocal.md 11–13, and the registered independent client's digest matches ConeVerdictLocal.md 35. The same scope, now including the independent client, showed no further difference from 958e2ebb through 7b44c5784a16f2ab34886e7d2e747c8bb566e3fe. That comparison is restricted to this scope.

## Remaining proof obligations in manuscript order

The following concern the active proof of the result. The same statement can be retained. Newly proved facts would have to feed the classified metric and volume law, without smuggling them into the source data. In the implementation X denotes the regular manifold and Y the whole affine cone. Below the mathematical letters follow the manuscript.

1. **Setup, lines 823–860.** The original action, complete gradient flow, regular form, positive finite weighted measure and Cartier power are present. The paper sets \(H=e^{-mf}h_g\), computes \(\Theta_H/m=\omega\), then compares with bounded local potentials. It extends the pluriharmonic differences by normality and obtains locally bounded weights of H on the whole variety before the global frame argument. The current proof supplies the needed bounds by finite singular projections, the maximum principle and propagation along orbits. Restore the printed extension step as an actual input to the global potential construction.
2. **Lemma 4.1, lines 862–914.** For each compact K give a neighborhood and one family vanishing near the singular set, with range in \([0,1]\), local uniform convergence to one on the regular part, and vanishing weighted gradient energy over K. The paper uses a resolution, the exceptional divisor, a convex function of \(1+\ell/j\), a lower Hessian bound and integrated estimates against \((q^*\omega)^{n-1}\). HomogeneousCutoff, ConeSublevelCutoff and ConeCapacity currently derive pointwise convergence on inner sublevels via homogeneous equations and the order-two gradient moment. For strict reproduction, retain the cited cutoff lemma in the stated generality and the manuscript's supplied derivation. The point case needs no negative wedge power.
3. **Lemma 4.2, lines 917–1005.** Obtain the full weighted integration by parts formula (4.1). For every smooth regular v with \(v,\Delta_fv\) locally bounded across singularities, obtain local finite energy from \((\eta\chi_j)^2v\) and Fatou, then remove the cutoff for every bounded compactly supported test locally Lipschitz on the regular part with finite weighted energy. Include tests whose support meets the singular set. ConeIntegration and ConeProductTest now specialize to smooth products of f and the potential difference. The full formula is needed for the printed tests in step 5.
4. **Lemma 4.3, lines 1007–1081.** Reuse the nowhere-zero weight section, canonical inverse density and the regular volume-ratio calculation. Use the extended H for a locally bounded global psh \(\varphi\) and the same \(\Omega\) in (4.2). Carry its actual character \(\Phi_t^*\Omega=e^{\kappa t}\Omega\) into weighted divergence. In the local coefficient convention \(s(\Phi_t x)=e^{rt}\det(D\Phi_t)^m s(x)\), this exponent is \(-2r/m\). Use invariance and Cartan to perform one additive normalization with \(\nabla f(\varphi)=2f\), tracking the constant scaling of the weights. Obtain \(\Delta_f f=\kappa-2f\) from this volume law and \(\Delta_f\varphi=2n-2f\) from the potential equation, then the backward-limit argument and lower normalization of \(\varphi\). ConeDrift currently invokes Hamilton's identity to get a constant drift for the difference. That scalar alone is not the character calculation in the paper.
5. **Lemma 4.5, lines 1095–1195.** Keep the normalized weighted measure and the same frame throughout. Remark 4.4 illustrates the flat case and supplies no numerical assumption in the general case.
   - First test the \(\varphi\) equation with \(\theta_R=\theta(f/R)\), and then \(f\theta_R\). Control the first tail and use the sign of the second error to obtain \(\int f\,d\mu=n\mu(X)\) and (4.3), \(\int f^2\,d\mu\le n(n+1)\mu(X)\). Gradient moments in the definition are different integrals.
   - Use pullback of the full weighted measure, the divergence formula and the first moment to prove \(0=t(\kappa\mu(X)-2\int f\,d\mu)\) for \(t>0\). Then \(\kappa=2n\) and (4.4) follow. The total mass equality is enough, without any assumption of pointwise invariance under dilation.
   - For \(R\ge n\) test the f equation with \((R-f)_+\). Use both moments and the split at R to obtain (4.5), \(\int|\nabla f|^2d\mu\le2n\mu(X)\).
   - For each fixed \(a>0\), use \(\theta_R e^{-a\varphi}\) on the harmonic difference. Remove the error as \(R\to\infty\), then send \(a\downarrow0\). Obtain \(\int|\nabla\varphi|^2d\mu=2n\mu(X)\). Use the mixed pairing, expand the square and deduce constancy. ConeEnergy.lean 161–227 instead tests the difference first with the cutoff, then with the cutoff times \(-R e^{-u/R}\) for shifted \(u=\varphi-f\). The single-limit estimate directly forces zero energy. This changes the dependence on all preceding integrals.
6. **Conclusion, lines 1197–1247.** Use the resulting constant difference to obtain \(i\partial\bar\partial f=\omega\), \(dV_g=C\Omega\) and Ricci vanishing from flatness of the canonical volume. ConeRegular.lean 63–80 currently obtains Ricci vanishing by subtracting the complex Hessian from the soliton equation. For the strict route include the real Hessian identity and gradient-length formula, then (4.6), the radius identities, level crossing and warped pairing. Reuse the actual metric computation and link inverse. Identify the global extension with the translate of the same psh \(\varphi\) by continuity and uniqueness. Use the current test identity, the absence of singular mass on both sides and the regular equality to conclude the global law. Retain the zero-dimensional treatment separately.

## Compiled dependency check

I ran an additional read-only Lean check with `../scratch/xzcheck --stdin` during reconciliation. Traversing existing constant values confirmed positive dependency paths in **both** endpoints to hamilton_identity, exists_const_driftLaplacian, weightedVolume_of_finiteGradientMoments, hasSublevelCutoffs_of_homogeneous, hasSublevelCutoffs_of_log, product_tests_of_compact_support, integral_driftLaplacian, drift_and_energy_eq_zero_of_smooth_tests, radial_metric and nonPluripolarTop_eq. The positive-dimensional proof also reaches isCurrentHessian_of_regular. The traversal visits names rooted at LeanGeometry, hence I use it only as evidence of presence. It does not certify absence of paths through private auxiliaries. The source comparison above establishes which calculation is used at each step.

<details><summary>Lean check, exit 0</summary>

```lean
import Lean
import LeanGeometry.Bridges.Kahler.SingularShrinker
import LeanGeometry.Bridges.Kahler.PointRigidity
open Lean
open LeanGeometry.Kahler.IsPositiveForm
open LeanGeometry.Kahler
open LeanGeometry
partial def visitCone (env : Environment) (n : Name) (visited : NameSet) : NameSet := Id.run do
  if visited.contains n || n.getRoot != `LeanGeometry then return visited
  let mut v := visited.insert n
  let some ci := env.find? n | return v
  let some val := ci.value? (allowOpaque := true) | return v
  for dep in val.getUsedConstants do
    v := visitCone env dep v
  return v
run_meta do
  for n in [ ``ricciFlatCone_of_singular_shrinker, ``ricciFlatCone_of_point_shrinker ] do
    let seen := visitCone (← getEnv) n {}
    logInfo m!"{n}, {seen.toList.length} directly or transitively referenced public names"
    for a in seen.toList do
      if ["of_smooth_tests","hamilton_identity","of_homogeneous","exists_const_driftLaplacian",
        "product_tests_of_compact_support","radial_metric","isCurrentHessian_of_regular",
        "normalized_rigidity_of_torus","of_cutoffs","hasSublevelCutoffs_of_log",
        "weightedVolume_of_finiteGradientMoments","weightedVolume_eq_withDensity",
        "exists_volume_of_anticanonical","nonPluripolarTop_eq","integral_driftLaplacian"].any
        (fun key ↦ a.toString.endsWith key) then
        logInfo m!"{a}"
```

</details>
