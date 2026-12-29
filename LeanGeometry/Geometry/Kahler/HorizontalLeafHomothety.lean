module

public import LeanGeometry.Geometry.Kahler.HorizontalHessianFlow
import Mathlib.Tactic.FinCases

/-! # Constancy of the metric in a radial parametrization

In the proof of Xu–Zhang Theorem 1.2, a horizontal leaf acquires its
Euclidean metric before the second use of the Bochner formula. Given a
holomorphic parametrization intertwining dilations and the gradient flow,
we prove constancy of the pulled back Kähler form by contraction to the
origin. No tangency, injectivity or normalization hypothesis is needed.
Taking the backward limit first identifies the pullbacks of the Kähler
form and the complex Hessian of the potential.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Real Set Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

private theorem fderiv_equivariant_smul {d : ℕ} {L : (Fin d → ℂ) → X} (hc : Continuous L)
    {F : X → X} {c : ℝ} (heq : ∀ y, F (L y) = L (c • y))
    (e q : Chart n X) {z : Fin d → ℂ} (hz : L z ∈ e.val.source)
    (he : DifferentiableAt ℂ (e.val ∘ L) z)
    (hq : DifferentiableAt ℂ (q.val ∘ L) (c • z))
    (hF : DifferentiableAt ℂ (q.val ∘ F ∘ e.val.symm) (e.val (L z))) (v : Fin d → ℂ) :
    fderiv ℂ (q.val ∘ F ∘ e.val.symm) (e.val (L z)) (fderiv ℂ (e.val ∘ L) z v) =
      c • fderiv ℂ (q.val ∘ L) (c • z) v := by
  let D : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := c • ContinuousLinearMap.id ℂ (Fin d → ℂ)
  have h : (q.val ∘ F ∘ e.val.symm) ∘ (e.val ∘ L) =ᶠ[𝓝 z] (q.val ∘ L) ∘ D := by
    filter_upwards [hc.continuousAt.eventually (e.val.open_source.eventually_mem hz)] with y hy
    change q.val (F (e.val.symm (e.val (L y)))) = q.val (L (c • y))
    rw [e.val.left_inv hy, heq]
  have hh := h.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z hF he, fderiv_comp (f := ⇑D) z hq D.differentiableAt, D.fderiv] at hh
  exact (DFunLike.congr_fun hh v).trans
    ((fderiv ℂ (q.val ∘ L) (c • z)).map_smul_of_tower c v)

private theorem pairing_smul_smul (B : V [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) (u v : V) :
    B ![r • u, r • v] = r ^ 2 * B ![u,v] := by
  have h : ![r • u, r • v] = fun i ↦ r • (![u,v] : Fin 2 → V) i := by
    funext i
    fin_cases i <;> rfl
  rw [h, B.map_smul_univ (fun _ ↦ r), Fin.prod_univ_two, smul_eq_mul, sq]

-- Before cancelling the dilation, its vanishing limit identifies the two pairings.
private theorem eq_of_scaled_limit {a b c : ℝ} {f : ℝ → ℝ} (hf : Tendsto f atBot (𝓝 c))
    (he : ∀ᶠ t in atBot, exp (2 * t) * f t = a + (exp (2 * t) - 1) * b) :
    a = c := by
  have hr : Tendsto (fun t : ℝ ↦ exp (2 * t)) atBot (𝓝 0) := by
    simpa only [two_mul, exp_add, zero_mul] using tendsto_exp_atBot.mul tendsto_exp_atBot
  have hab : a = b := by
    have h := tendsto_nhds_unique ((hr.mul hf).congr' he)
      (tendsto_const_nhds.add ((hr.sub tendsto_const_nhds).mul tendsto_const_nhds))
    rw [zero_mul, zero_sub, neg_mul, one_mul, ← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h.symm
  apply tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hf
  filter_upwards [he] with t ht
  rw [← hab, sub_mul, one_mul, add_sub_cancel] at ht
  exact mul_left_cancel₀ (exp_ne_zero _) ht.symm

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- If a map acts by a real dilation in a parametrization, its pullback
on the parametrized vectors has the square of that scale factor. -/
theorem pullbackPairing_eq_sq_mul_of_equivariant (b : ↥(closedForms n X))
    {F : X → X} (hF : Continuous F) {d : ℕ} {L : (Fin d → ℂ) → X} (hc : Continuous L)
    {r : ℝ} (heq : ∀ y, F (L y) = L (r • y))
    (e q : Chart n X) {z : Fin d → ℂ} (hz : L z ∈ e.val.source)
    (hq : L (r • z) ∈ q.val.source)
    (heL : DifferentiableAt ℂ (e.val ∘ L) z)
    (hqL : DifferentiableAt ℂ (q.val ∘ L) (r • z))
    (hd : DifferentiableAt ℂ (q.val ∘ F ∘ e.val.symm) (e.val (L z)))
    (u v : Fin d → ℂ) :
    pullbackPairing b F e (e.val (L z)) (fderiv ℂ (e.val ∘ L) z u) (fderiv ℂ (e.val ∘ L) z v) =
      r ^ 2 * b.val q (q.val (L (r • z)))
        ![fderiv ℂ (q.val ∘ L) (r • z) u, fderiv ℂ (q.val ∘ L) (r • z) v] := by
  have hqF : F (e.val.symm (e.val (L z))) ∈ q.val.source := by
    rwa [e.val.left_inv hz, heq]
  have hD := fderiv_equivariant_smul hc heq e q hz heL hqL hd
  rw [pullbackPairing_apply b hF e q (e.val.map_source hz) hqF hd, hD, hD,
    pairing_smul_smul, Function.comp_apply, Function.comp_apply, e.val.left_inv hz, heq]

/-- A holomorphic map taking real dilations to a homogeneous gradient
flow pulls the ambient Kähler form back to a constant form, given by
its value at zero. -/
theorem IsPositiveForm.horizontal_pairing_eq_at_zero (hw : IsPositiveForm w)
    (p : FunR) (Ψ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Ψ t x) univ)
    (hscl : ∀ t x, p (Ψ t x) = exp (2 * t) * p x)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Ψ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Ψ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    {d : ℕ} (L : (Fin d → ℂ) → X) (hc : Continuous L)
    (hL : ∀ (e : Chart n X) z, L z ∈ e.val.source → ContDiffAt ℂ ω (e.val ∘ L) z)
    (heq : ∀ t z, Ψ t (L z) = L (exp t • z))
    (e q : Chart n X) (z : Fin d → ℂ)
    (hz : L z ∈ e.val.source) (hq : L 0 ∈ q.val.source)
    (u v : Fin d → ℂ) :
    w.val e (e.val (L z)) ![fderiv ℂ (e.val ∘ L) z u, fderiv ℂ (e.val ∘ L) z v] =
      w.val q (q.val (L 0)) ![fderiv ℂ (q.val ∘ L) 0 u, fderiv ℂ (q.val ∘ L) 0 v] := by
  have ht : Tendsto (fun t : ℝ ↦ exp t • z) atBot (𝓝 0) := by
    simpa only [zero_smul] using tendsto_exp_atBot.smul_const z
  have hqL := hL q 0 hq
  have hb := (w.property.2.1 q _ (q.val.map_source hq)).1.continuousAt.tendsto.comp
    (hqL.continuousAt.tendsto.comp ht)
  have hJ (a : Fin d → ℂ) : Tendsto (fun t : ℝ ↦ fderiv ℂ (q.val ∘ L) (exp t • z) a)
      atBot (𝓝 (fderiv ℂ (q.val ∘ L) 0 a)) :=
    ((hqL.continuousAt_fderiv (by simp)).clm_apply continuousAt_const).tendsto.comp ht
  have hlim := hb.eval ((hJ u).matrixVecCons ((hJ v).matrixVecCons
    (tendsto_const_nhds (x := (![] : Fin 0 → V)))))
  refine eq_of_scaled_limit (b := (ddC n X p).val e (e.val (L z))
    ![fderiv ℂ (e.val ∘ L) z u, fderiv ℂ (e.val ∘ L) z v]) hlim ?_
  filter_upwards [(hc.continuousAt.tendsto.comp ht).eventually
    (q.val.open_source.eventually_mem hq)] with t htq
  have hx := e.val.map_source hz
  have hqt : Ψ t (e.val.symm (e.val (L z))) ∈ q.val.source := by
    rw [e.val.left_inv hz, heq]
    exact htq
  have hΨ : Continuous (Ψ t) := Ψ.continuous continuous_const continuous_id
  have hF := (hd t e q _ hx hqt).1.differentiableAt two_ne_zero
  have h := pullbackPairing_eq_sq_mul_of_equivariant w hΨ hc (heq t) e q hz htq
    ((hL e z hz).differentiableAt (by simp))
    ((hL q _ htq).differentiableAt (by simp)) hF u v
  rw [hw.pullbackPairing_of_homogeneous p Ψ hγ hscl hd e hx, sq, ← exp_add, ← two_mul] at h
  exact h.symm

end LeanGeometry.Kahler
