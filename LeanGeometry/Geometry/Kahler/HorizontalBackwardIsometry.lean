module

public import LeanGeometry.Geometry.Kahler.HorizontalHessianFlow
public import LeanGeometry.Geometry.Kahler.HorizontalBackwardZero
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Holomorphic normalization of the flow differential

Undo the horizontal dilation by a holomorphic endomorphism of the source
tangent bundle. This gives a holomorphic family of isometries covering
the flow, including at points where the projection has rank zero.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Complex Set
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem differentiableAt_matrix_of_bar_zero {P : V → M} {z : V}
    (hd : DifferentiableAt ℝ P z) (hb : ∀ v, wirtingerBar P z v = 0) :
    DifferentiableAt ℂ P z := by
  have hi (v : V) : fderiv ℝ P z (I • v) = I • fderiv ℝ P z v := by
    have h := hb (I • v)
    rw [wirtingerBar, smul_smul, I_mul_I, neg_one_smul, map_neg, smul_neg,
      smul_eq_zero, or_iff_right (inv_ne_zero two_ne_zero), ← sub_eq_add_neg,
      sub_eq_zero] at h
    exact h
  let L : V →L[ℂ] M := {
    toFun := fderiv ℝ P z
    map_add' := map_add _
    map_smul' := fun c v ↦ by
      change fderiv ℝ P z (c • v) = c • fderiv ℝ P z v
      rw [← Complex.re_add_im c, add_smul, mul_smul, Complex.coe_smul,
        Complex.coe_smul, map_add, map_smul, map_smul, hi]
      simp only [add_smul, mul_smul, Complex.coe_smul]
    cont := (fderiv ℝ P z).continuous }
  exact (differentiableAt_iff_restrictScalars ℝ hd).mpr ⟨L, rfl⟩

/-- A holomorphic projection provides a holomorphic family of isometries
after undoing horizontal scaling in the flow differential. -/
theorem IsPositiveForm.exists_holomorphic_isometry_of_homogeneous (hw : IsPositiveForm w)
    (p : FunR) (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Φ t x) univ)
    (hp : ∀ t x, p (Φ t x) = Real.exp (2 * t) * p x)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (t : ℝ) (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hq : Φ t (e.val.symm z) ∈ q.val.source)
    (hi : ∀ x ∈ e.val.target, let P := (metricMatrix w e x)⁻¹ * metricMatrix (ddC n X p) e x
      P ^ 2 = P)
    (hb : ∀ x ∈ e.val.target, ∀ u,
      wirtingerBar (fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix (ddC n X p) e y) x u = 0) :
    let F := q.val ∘ Φ t ∘ e.val.symm
    let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
    ∃ A : V → M, (∀ᶠ x in 𝓝 z, DifferentiableAt ℂ A x ∧ DifferentiableAt ℂ F x ∧
        ∀ v, w.val q (F x) ![A x *ᵥ v, I • (A x *ᵥ v)] = w.val e x ![v, I • v]) ∧
      ∀ v, fderiv ℂ F z v = A z *ᵥ (Real.exp t • (P *ᵥ v) + (v - P *ᵥ v)) := by
  intro F P
  let Q := fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix (ddC n X p) e y
  let J := fun y ↦ LinearMap.toMatrix' (fderiv ℂ F y).toLinearMap
  let r := Real.exp t
  let A := fun y ↦ J y * ((r⁻¹ : ℝ) • Q y + (1 - Q y))
  have hscale (x : V) (hx : x ∈ e.val.target) (v : V) :
      fderiv ℂ F x v = A x *ᵥ (r • (Q x *ᵥ v) + (v - Q x *ᵥ v)) := by
    let u := r • (Q x *ᵥ v) + (v - Q x *ᵥ v)
    have hu : Q x *ᵥ u = r • (Q x *ᵥ v) := by
      unfold u
      rw [mulVec_add, mulVec_smul, mulVec_sub, mulVec_mulVec, ← sq, show Q x ^ 2 = Q x from hi x hx,
        sub_self, add_zero]
    change _ = (J x * _) *ᵥ u
    rw [← mulVec_mulVec, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, hu,
      inv_smul_smul₀ (Real.exp_ne_zero t), show u - r • (Q x *ᵥ v) = v - Q x *ᵥ v from
        add_sub_cancel_left _ _, add_sub_cancel]
    exact (LinearMap.toMatrix'_mulVec _ _).symm
  refine ⟨A, ?_, hscale z hz⟩
  have hc : Continuous (Φ t) := Φ.continuous continuous_const continuous_id
  filter_upwards [e.val.open_target.eventually_mem hz,
    (hc.continuousAt.comp (e.val.continuousAt_symm hz)).eventually
      (q.val.open_source.eventually_mem hq)] with x hx hxq
  have hF : ContDiffAt ℂ 2 F x := (hd t e q x hx hxq).1
  have hQ := differentiableAt_matrix_of_bar_zero
    ((hw.contDiffAt_inverse_mul_metricMatrix (ddC n X p) e hx).differentiableAt (by simp)) (hb x hx)
  have hJ : DifferentiableAt ℂ J x := by
    have h := (hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    exact differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦
      differentiableAt_pi.mp (h.clm_apply (differentiableAt_const (Pi.single j 1))) i
  refine ⟨?_, hF.differentiableAt two_ne_zero, ?_⟩
  · have hM : DifferentiableAt ℂ (fun y ↦ r⁻¹ • Q y + (1 - Q y)) x :=
      (hQ.const_smul (r⁻¹ : ℝ)).add ((differentiableAt_const (1 : M)).sub hQ)
    refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
    unfold A
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_pi.mp (differentiableAt_pi.mp hJ i) k).mul
        (differentiableAt_pi.mp (differentiableAt_pi.mp hM k) j)
  obtain ⟨L, hL, hD⟩ := (hw.exists_isometry_of_homogeneous p Φ hγ hp hd t e q hx hxq
    (hi x hx)).2
  intro v
  have he : A x *ᵥ v = L v := by
    let u := r⁻¹ • (Q x *ᵥ v) + (v - Q x *ᵥ v)
    have hu : Q x *ᵥ u = r⁻¹ • (Q x *ᵥ v) := by
      unfold u
      rw [mulVec_add, mulVec_smul, mulVec_sub, mulVec_mulVec, ← sq, show Q x ^ 2 = Q x from hi x hx,
        sub_self, add_zero]
    have hv : r • (Q x *ᵥ u) + (u - Q x *ᵥ u) = v := by
      rw [hu, smul_inv_smul₀ (Real.exp_ne_zero t),
        show u - r⁻¹ • (Q x *ᵥ v) = v - Q x *ᵥ v from add_sub_cancel_left _ _, add_sub_cancel]
    have h := (hscale x hx u).symm.trans (hD u)
    change A x *ᵥ (r • (Q x *ᵥ u) + (u - Q x *ᵥ u)) = L (r • (Q x *ᵥ u) + (u - Q x *ᵥ u)) at h
    rwa [hv] at h
  rw [he]
  exact hL v

end LeanGeometry.Kahler
