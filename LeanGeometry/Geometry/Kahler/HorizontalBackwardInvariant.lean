module

public import LeanGeometry.Geometry.Kahler.GradientTrajectory
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Symmetries of a rescaled gradient limit

A holomorphic isometry fixing the potential transports every gradient
trajectory to the one with transformed initial condition. The rescaled
limit consequently has the same symmetry.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem gradient_of_isometry (hw : IsPositiveForm w)
    (D : X ≃ₜ X) (f : FunR) (hf : ∀ x, f (D x) = f x)
    (e q : Chart n X) {z : V} (hz : z ∈ e.val.target) (hq : D (e.val.symm z) ∈ q.val.source)
    (hd : DifferentiableAt ℂ (q.val ∘ D ∘ e.val.symm) z)
    (hi : let F := q.val ∘ D ∘ e.val.symm
          ∀ u v, w.val e z ![u,v] = w.val q (F z) ![fderiv ℂ F z u, fderiv ℂ F z v]) :
    let F := q.val ∘ D ∘ e.val.symm
    fderiv ℂ F z (hw.chartGradient f e z) = hw.chartGradient f q (F z) := by
  intro F
  let L := fderiv ℂ F z
  have ht : F z ∈ q.val.target := q.val.map_source hq
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    by_contra hn
    have h := hw e z hz v hn
    rw [hi, hv] at h
    change 0 < (w.val q (F z)).curryLeft 0 ![L (Complex.I • v)] at h
    rw [map_zero] at h
    exact lt_irrefl _ h
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  have he : (f ∘ q.val.symm) ∘ F =ᶠ[𝓝 z] f ∘ e.val.symm := by
    filter_upwards [(D.continuous.continuousAt.comp (e.val.continuousAt_symm hz)).eventually
      (q.val.open_source.eventually_mem hq)] with y hy
    simp only [F, Function.comp_apply, q.val.left_inv (show D (e.val.symm y) ∈ q.val.source
      from hy), hf]
  have he' := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z ((smooth_in_chart f q ht).differentiableAt (by simp))
    (hd.restrictScalars ℝ), hd.fderiv_restrictScalars ℝ] at he'
  apply (hw.contraction_invertible q ht).injective
  refine ContinuousAlternatingMap.ext fun u ↦ ?_
  obtain ⟨v,hv⟩ := hs (-Complex.I • u 0)
  have hu : u = ![Complex.I • L v] := by
    rw [hv, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    funext i
    fin_cases i
    rfl
  rw [hu]
  change w.val q (F z) ![L (hw.chartGradient f e z), Complex.I • L v] =
    w.val q (F z) ![hw.chartGradient f q (F z), Complex.I • L v]
  rw [hw.chartGradient_pairing f q ht, ← map_smul, ← hi, hw.chartGradient_pairing f e hz]
  exact (DFunLike.congr_fun he' v).symm

/-- A holomorphic isometry preserving the potential commutes with its
gradient flow and preserves every locally uniform rescaled limit. -/
theorem IsPositiveForm.rescaled_limit_eq_of_isometry [T2Space X]
    (hw : IsPositiveForm w) (f : FunR)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {a b : ℝ} {G : X → ℝ} (hlim : TendstoLocallyUniformly
      (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + b)) G atTop)
    (D : X ≃ₜ X) (hf : ∀ x, f (D x) = f x)
    (hD : ∀ (e q : Chart n X) z, z ∈ e.val.target → D (e.val.symm z) ∈ q.val.source →
      let F := q.val ∘ D ∘ e.val.symm
      ContDiffAt ℂ ω F z ∧ ∀ u v, w.val e z ![u,v] =
        w.val q (F z) ![fderiv ℂ F z u, fderiv ℂ F z v]) :
    (∀ t x, Φ t (D x) = D (Φ t x)) ∧ ∀ x, G (D x) = G x := by
  have hflow (t : ℝ) (x : X) : Φ t (D x) = D (Φ t x) := by
    let γ := fun r ↦ Φ r x
    have hm : hw.IsGradientCurveOn f (D ∘ γ) univ := by
      intro r hr
      have hc : ContinuousAt γ r := (hγ x r hr).1
      refine ⟨D.continuous.continuousAt.comp hc, fun q hq ↦ ?_⟩
      let e := achart V (γ r)
      have he : γ r ∈ e.val.source := mem_chart_source _ _
      have hz := e.val.map_source he
      have hq' : D (e.val.symm (e.val (γ r))) ∈ q.val.source := by rwa [e.val.left_inv he]
      obtain ⟨hd,hi⟩ := hD e q _ hz hq'
      have h := hd.differentiableAt (by simp)
      have h' := (h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r ((hγ x r hr).2 e he)
      change HasDerivAt _ (fderiv ℂ (q.val ∘ D ∘ e.val.symm) (e.val (γ r))
        (hw.chartGradient f e (e.val (γ r)))) r at h'
      rw [gradient_of_isometry hw D f hf e q hz hq' h hi, Function.comp_apply,
        Function.comp_apply, e.val.left_inv he] at h'
      apply h'.congr_of_eventuallyEq
      filter_upwards [hc.eventually (e.val.open_source.eventually_mem he)] with s hs
      change q.val (D (γ s)) = q.val (D (e.val.symm (e.val (γ s))))
      rw [e.val.left_inv hs]
    exact ((hγ (D x)).eqOn hm isOpen_univ isPreconnected_univ (mem_univ 0)
      (by simp [γ, Φ.map_zero_apply])) (mem_univ t)
  refine ⟨hflow,fun x ↦ ?_⟩
  have ht (y : X) := hlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ y)
  exact tendsto_nhds_unique (ht (D x)) ((ht x).congr' (Eventually.of_forall
    fun t ↦ by simp only [hflow, hf]))

end LeanGeometry.Kahler
