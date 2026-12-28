module

public import LeanGeometry.Geometry.Kahler.FlowPairing
public import LeanGeometry.Geometry.Kahler.GradientPairing
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! # Differential estimate for rescaled potentials

Apply Cauchy–Schwarz in the target metric to the true spatial
differential. Bounds on the two rescalings give a source estimate
that is independent of time.
-/

public section
namespace LeanGeometry.Kahler
open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- At time zero the line pairing recovers the original metric. -/
theorem pullbackPairing_zero (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) :
    pullbackPairing w (Φ 0) e z u v = w.val e z ![u,v] := by
  have h : e.val ∘ Φ 0 ∘ e.val.symm =ᶠ[𝓝 z] id := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    simp only [Function.comp_apply,Φ.map_zero_apply,e.val.right_inv hy,id_eq]
  have hx : Φ 0 (e.val.symm z) ∈ e.val.source := by
    rw [Φ.map_zero_apply]; exact e.val.map_target hz
  have hd : DifferentiableAt ℂ (e.val ∘ Φ 0 ∘ e.val.symm) z :=
    differentiableAt_id.congr_of_eventuallyEq h
  rw [pullbackPairing_apply w (P := Φ 0) (Φ.continuous continuous_const continuous_id) e e hz hx hd,
    h.eq_of_nhds,h.fderiv_eq (𝕜 := ℂ),fderiv_id]
  rfl

/-- The scaled differential is bounded using only the original metric
and normalized potential, even when neither is globally bounded. -/
theorem IsPositiveForm.rescaled_differential_le (hw : IsPositiveForm w)
    (f : FunR) {a b δ : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ δ)
    (hen : ∀ x, hw.gradientSq f x ≤ 2 * a * (f x + b))
    {P : X → X} (hc : Continuous P)
    (e q : Chart n X) {z : V} (hz : z ∈ e.val.target) (hq : P (e.val.symm z) ∈ q.val.source)
    (hd : DifferentiableAt ℂ (q.val ∘ P ∘ e.val.symm) z)
    (hf : δ * (f (P (e.val.symm z)) + b) ≤ f (e.val.symm z) + b)
    (hg : ∀ v : V, δ * pullbackPairing w P e z v (Complex.I • v) ≤
      w.val e z ![v, Complex.I • v]) :
    let H := fun y ↦ δ * (f (P (e.val.symm y)) + b)
    DifferentiableAt ℝ H z ∧ ∀ v : V,
      fderiv ℝ H z v ^ 2 ≤ 2 * a * (f (e.val.symm z) + b) * w.val e z ![v, Complex.I • v] := by
  intro H
  let F := q.val ∘ P ∘ e.val.symm
  have ht : F z ∈ q.val.target := q.val.map_source hq
  have he : H =ᶠ[𝓝 z] (fun y ↦ δ * ((f ∘ q.val.symm) (F y) + b)) := by
    filter_upwards [(hc.continuousAt.comp (e.val.continuousAt_symm hz)).eventually
      (q.val.open_source.eventually_mem hq)] with y hy
    simp only [H,F,Function.comp_apply,
      q.val.left_inv (show P (e.val.symm y) ∈ q.val.source from hy)]
  have h0 := ((smooth_in_chart f q ht).differentiableAt (by simp)).hasFDerivAt.comp z
    (hd.hasFDerivAt.restrictScalars ℝ)
  have hH := ((h0.add_const b).const_mul δ).congr_of_eventuallyEq he
  refine ⟨hH.differentiableAt,fun v ↦ ?_⟩
  let u := fderiv ℂ F z v
  have hdf : fderiv ℝ H z v = δ * w.val q (F z) ![hw.chartGradient f q (F z), Complex.I • u] := by
    rw [hH.fderiv, hw.chartGradient_pairing f q ht]
    rfl
  have hm : δ * w.val q (F z) ![u, Complex.I • u] ≤ w.val e z ![v, Complex.I • v] := by
    have h := hg v
    rw [pullbackPairing_apply w hc e q hz hq hd, map_smul] at h
    exact h
  have hne : 0 ≤ w.val q (F z) ![u, Complex.I • u] := by
    by_cases hu : u = 0
    · rw [hu,(w.val q (F z)).map_coord_zero (0 : Fin 2) rfl]
    exact (hw q _ ht u hu).le
  have hess : δ * w.val q (F z) ![hw.chartGradient f q (F z),Complex.I • hw.chartGradient f q (F z)] ≤
      2 * a * (f (e.val.symm z) + b) := by
    rw [← hw.gradientSq_apply f q ht, show q.val.symm (F z) = _ from q.val.left_inv hq]
    refine (mul_le_mul_of_nonneg_left (hen _) hl).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hf (mul_nonneg zero_le_two ha)
  have hsq := hw.chartPairing_sq_le q ht (hw.chartGradient f q (F z)) u
  rw [hdf,mul_pow]
  refine (mul_le_mul_of_nonneg_left hsq (sq_nonneg δ)).trans ?_
  rw [sq, mul_mul_mul_comm]
  exact mul_le_mul hess hm (mul_nonneg hl hne)
    ((mul_nonneg hl (by
      rw [← hw.gradientSq_apply f q ht]
      exact hw.gradientSq_nonneg _ _)).trans hess)

end LeanGeometry.Kahler
