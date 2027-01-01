module

public import LeanGeometry.Bridges.Kahler.TestComplexHessian

/-! # Pullback of the complex Hessian of a differential form

Only the germs of the forms need agree under pullback. The map may have
critical points, and its source and target may differ in dimension.
-/

public section
namespace LeanGeometry.Kahler

open Filter TestFunction TopologicalSpace ContinuousAlternatingMap
open scoped Topology ContDiff Distributions

variable {m n k : ℕ} {U : Opens (Fin m → ℂ)} {V : Opens (Fin n → ℂ)}
local notation "E" => (Fin m → ℂ)
local notation "G" => (Fin n → ℂ)

/-- The complex Hessian of a complex-valued real form, with the normalization
of `testDDC`, defined without a support condition. -/
@[expose] noncomputable def formDDC (R : E → E [⋀^Fin k]→L[ℝ] ℂ) (z : E) :
    E [⋀^Fin (k + 2)]→L[ℝ] ℂ :=
  let J := Complex.I • ContinuousLinearMap.id ℝ E
  (1 / 2 : ℝ) • extDeriv (fun y ↦
    (extDeriv (fun x ↦ (R x).compContinuousLinearMap J) y).compContinuousLinearMap (-J)) z

/-- Evaluation of the test operator agrees with the local operator. -/
theorem testDDC_eq_formDDC (θ : 𝓓(U, E [⋀^Fin k]→L[ℝ] ℂ)) (z : E) :
    testDDC U k θ z = formDDC θ z := by
  simp only [testDDC, formDDC, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    coe_extDerivCLM, postcompCLM_apply]
  rfl

private noncomputable def rotatedD (c : ℂ) (θ : E → E [⋀^Fin k]→L[ℝ] ℂ) :
    E → E [⋀^Fin (k + 1)]→L[ℝ] ℂ :=
  extDeriv (fun x ↦ (θ x).compContinuousLinearMap (c • ContinuousLinearMap.id ℝ E))

private theorem formDDC_eq_rotatedD (θ : E → E [⋀^Fin k]→L[ℝ] ℂ) (z : E) :
    formDDC θ z = (1 / 2 : ℝ) • rotatedD (-Complex.I) (rotatedD Complex.I θ) z := by
  have hj : (-Complex.I) • ContinuousLinearMap.id ℝ E =
      -(Complex.I • ContinuousLinearMap.id ℝ E) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change (-Complex.I) • v = -(Complex.I • v)
    exact _root_.neg_smul Complex.I v
  simp only [formDDC, rotatedD, hj]

private theorem rotatedD_pullback (c : ℂ) {F : E → G} {z : E}
    (hF : ContDiffAt ℂ 2 F z) {θ : E → E [⋀^Fin k]→L[ℝ] ℂ}
    {R : G → G [⋀^Fin k]→L[ℝ] ℂ} (hR : DifferentiableAt ℝ R (F z))
    (he : ∀ᶠ x in 𝓝 z, θ x = (R (F x)).compContinuousLinearMap (fderiv ℝ F x)) :
    rotatedD c θ z = (rotatedD c R (F z)).compContinuousLinearMap (fderiv ℝ F z) := by
  let P := compContinuousLinearMapCLM (ι := Fin k) (F := ℂ) (c • ContinuousLinearMap.id ℝ E)
  let Q := compContinuousLinearMapCLM (ι := Fin k) (F := ℂ) (c • ContinuousLinearMap.id ℝ G)
  have hp : P ∘ θ =ᶠ[𝓝 z] fun x ↦ (Q (R (F x))).compContinuousLinearMap (fderiv ℝ F x) := by
    filter_upwards [he, hF.eventually (by simp)] with x hx hd
    change (θ x).compContinuousLinearMap (c • ContinuousLinearMap.id ℝ E) =
      ((R (F x)).compContinuousLinearMap (c • ContinuousLinearMap.id ℝ G)).compContinuousLinearMap
        (fderiv ℝ F x)
    rw [hx, (hd.differentiableAt two_ne_zero).fderiv_restrictScalars ℝ]
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    simp only [compContinuousLinearMap_apply]
    apply congrArg (R (F x))
    funext i
    exact map_smul (fderiv ℂ F x) c (v i)
  exact hp.extDeriv_eq.trans (extDeriv_pullback
    (Q.differentiableAt.comp (F z) hR) (hF.restrict_scalars ℝ) (by simp))

/-- The Hessian of a pullback only depends on the germ of the pulled-back form.
The ambient form need only be twice continuously differentiable at the image point. -/
theorem formDDC_pullback {F : E → G} {z : E} (hF : ContDiffAt ℂ 2 F z)
    {θ : E → E [⋀^Fin k]→L[ℝ] ℂ} {R : G → G [⋀^Fin k]→L[ℝ] ℂ}
    (hR : ContDiffAt ℝ 2 R (F z))
    (he : ∀ᶠ x in 𝓝 z, θ x = (R (F x)).compContinuousLinearMap (fderiv ℝ F x)) :
    formDDC θ z = (formDDC R (F z)).compContinuousLinearMap (fderiv ℝ F z) := by
  have hd : ∀ᶠ x in 𝓝 z, rotatedD Complex.I θ x =
      (rotatedD Complex.I R (F x)).compContinuousLinearMap (fderiv ℝ F x) := by
    filter_upwards [hF.eventually (by simp),
      hF.continuousAt.eventually (hR.eventually (by simp)),
      eventually_eventually_nhds.mpr he] with x hx hr he'
    exact rotatedD_pullback Complex.I hx (hr.differentiableAt two_ne_zero) he'
  have hr : DifferentiableAt ℝ (rotatedD Complex.I R) (F z) := by
    let Q := compContinuousLinearMapCLM (ι := Fin k) (F := ℂ)
      (Complex.I • ContinuousLinearMap.id ℝ G)
    have hQ := Q.contDiff.contDiffAt.comp (F z) hR
    have h := (alternatizeUncurryFinCLM ℝ G ℂ (n := k)).differentiableAt.comp (F z)
      (hQ.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
    exact h
  rw [formDDC_eq_rotatedD, formDDC_eq_rotatedD, rotatedD_pullback (-Complex.I) hF hr hd]
  rfl

/-- Two ambient representatives whose pullbacks agree near the same point
have equal pulled-back complex Hessians there, even at critical points. -/
theorem formDDC_pullback_congr {l : ℕ} {F : E → G} {P : E → Fin l → ℂ} {z : E}
    (hF : ContDiffAt ℂ 2 F z) (hP : ContDiffAt ℂ 2 P z)
    {R : G → G [⋀^Fin k]→L[ℝ] ℂ} {S : (Fin l → ℂ) → (Fin l → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    (hR : ContDiffAt ℝ 2 R (F z)) (hS : ContDiffAt ℝ 2 S (P z))
    (he : ∀ᶠ x in 𝓝 z, (R (F x)).compContinuousLinearMap (fderiv ℝ F x) =
      (S (P x)).compContinuousLinearMap (fderiv ℝ P x)) :
    (formDDC R (F z)).compContinuousLinearMap (fderiv ℝ F z) =
      (formDDC S (P z)).compContinuousLinearMap (fderiv ℝ P z) := by
  let θ (x : E) := (R (F x)).compContinuousLinearMap (fderiv ℝ F x)
  exact (formDDC_pullback (θ := θ) hF hR (Eventually.of_forall fun _ ↦ rfl)).symm.trans
    (formDDC_pullback hP hS he)

/-- A test form agreeing locally with the pullback of an ambient form has
the pulled-back complex Hessian at the center. -/
theorem testDDC_pullback_form {F : E → G} {z : E} (hF : ContDiffAt ℂ 2 F z)
    {θ : 𝓓(U, E [⋀^Fin k]→L[ℝ] ℂ)} {R : G → G [⋀^Fin k]→L[ℝ] ℂ}
    (hR : ContDiffAt ℝ 2 R (F z))
    (he : ∀ᶠ x in 𝓝 z, θ x = (R (F x)).compContinuousLinearMap (fderiv ℝ F x)) :
    testDDC U k θ z = (formDDC R (F z)).compContinuousLinearMap (fderiv ℝ F z) :=
  (testDDC_eq_formDDC θ z).trans (formDDC_pullback hF hR he)

/-- If the germs of two test forms agree under holomorphic pullback,
so do their complex Hessians at the center. -/
theorem testDDC_pullback {F : E → G} {z : E}
    (hF : ContDiffAt ℂ 2 F z) {θ : 𝓓(U, E [⋀^Fin k]→L[ℝ] ℂ)}
    {η : 𝓓(V, G [⋀^Fin k]→L[ℝ] ℂ)}
    (he : ∀ᶠ x in 𝓝 z, θ x = (η (F x)).compContinuousLinearMap (fderiv ℝ F x)) :
    testDDC U k θ z = (testDDC V k η (F z)).compContinuousLinearMap (fderiv ℝ F z) := by
  rw [testDDC_eq_formDDC η]
  exact testDDC_pullback_form hF (η.contDiff.contDiffAt.of_le (by simp)) he

end LeanGeometry.Kahler
