module

public import LeanGeometry.Bridges.Kahler.GlobalVarianceFlow
public import LeanGeometry.Bridges.Kahler.GlobalVarianceKernel
import LeanGeometry.Geometry.Kahler.GlobalVarianceProjection
import Mathlib.Geometry.Manifold.Complex

/-! # Orthogonality of invariant scores to holomorphic functions

The nearest element of the weak adjoint kernel is holomorphic, hence
backward translation preserves membership. Contraction and uniqueness
force invariance. One compact sublevel of a homogeneous function then
gives a global maximum, proving that the nearest element is constant.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Set Filter MeasureTheory Complex
open scoped Manifold ContDiff ComplexConjugate Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem constant_of_backward_invariant [PreconnectedSpace X]
    {a : ℝ} (ha : 0 < a) (Φ : Flow ℝ X) (G : X → ℝ)
    (hG : IsCompact {x | G x ≤ 1})
    (hscale : ∀ t x, G (Φ t x) = Real.exp (2 * a * t) * G x)
    {u : X → ℂ} (hu : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, ℂ) u)
    (hi : ∀ t ≤ 0, ∀ x, u (Φ t x) = u x) : ∃ c, ∀ x, u x = c := by
  cases isEmpty_or_nonempty X with
  | inl he => exact ⟨0, fun x ↦ isEmptyElim x⟩
  | inr hn =>
    have h (x : X) : ∃ y ∈ {y | G y ≤ 1}, u y = u x := by
      by_cases hx : G x ≤ 1
      · exact ⟨x, hx, rfl⟩
      have hpos : 0 < G x := zero_lt_one.trans (lt_of_not_ge hx)
      let t := -(G x) / (2 * a)
      have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le) (by positivity)
      refine ⟨Φ t x, ?_, hi t ht x⟩
      change G (Φ t x) ≤ 1
      rw [hscale, show 2 * a * t = -G x from mul_div_cancel₀ _ (by positivity : 2 * a ≠ 0),
        Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
      exact le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
    obtain ⟨p, hp, _⟩ := h hn.some
    obtain ⟨q, _, hq⟩ := hG.exists_isMaxOn ⟨p, hp⟩ hu.continuous.norm.continuousOn
    have hm : IsMaxOn (norm ∘ u) univ q := by
      intro x _
      obtain ⟨y, hy, he⟩ := h x
      change ‖u x‖ ≤ ‖u q‖
      rw [← he]
      exact hq hy
    exact ⟨u q, fun x ↦ hu.mdifferentiableOn.eqOn_of_isPreconnected_of_isMaxOn_norm
      isPreconnected_univ isOpen_univ (mem_univ q) hm (mem_univ x)⟩

variable [T2Space X] [SigmaCompactSpace X]

private theorem weak_kernel_of_holomorphic (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    [IsFiniteMeasure (hw.measureOfVolume Ω)] (u : FunC)
    (hu : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, ℂ) u) (t : FunC) (ht : HasCompactSupport (t : X → ℂ)) :
    (∫ x, conj (u x) * hw.fiberLaplacian Ω t x ∂(hw.measureOfVolume Ω)) = 0 := by
  rw [(hw.integral_fiberLaplacian_mul_of_hasCompactSupport Ω u t ht).2]
  refine Eq.trans (integral_congr_ae ?_) (integral_zero X ℂ)
  refine ae_of_all _ fun x ↦ ?_
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source V x
  have hd := hu x
  rw [mdifferentiableAt_iff, ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at hd
  have h := (barCoeffs_eq_zero_iff
    ((smooth_complex_in_chart u e (e.val.map_source hx)).differentiableAt (by simp))).mpr hd.2
  change star (barCoeffs (u ∘ e.val.symm) (e.val x)) ⬝ᵥ _ = _
  rw [h, star_zero, zero_dotProduct]

variable [PreconnectedSpace X]

/-- The invariant score has constant projection onto the square-integrable
smooth holomorphic functions. Only one compact homogeneous sublevel is needed. -/
theorem integral_centered_eq_zero_of_gradient_flow (hw : IsPositiveForm w) (f : FunR)
    (hf : ∀ c, IsCompact {x | f x ≤ c})
    {a : ℝ} (ha : 0 < a) (F : FunR) (hF : ∀ c, IsCompact {x | F x ≤ c})
    (hg : ∀ x, hw.gradientSq F x ≤ 2 * a * F x)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hr : ∀ t, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (Φ t))
    (hc : ∀ t, MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, V) (Φ t))
    (G : X → ℝ) (hG : IsCompact {x | G x ≤ 1})
    (hscale : ∀ t x, G (Φ t x) = Real.exp (2 * a * t) * G x)
    (Ω : PositiveVolume n X) [IsFiniteMeasure (hw.measureOfVolume Ω)]
    (hi : ∀ x, let e := achart V x
      fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) (e.val x)
        (I • hw.chartGradient f e (e.val x)) = 0)
    (S : FunC) (hS : MemLp (S : X → ℂ) 2 (hw.measureOfVolume Ω))
    (hR : ∀ x, let e := achart V x
      fderiv ℝ (S ∘ e.val.symm) (e.val x) (I • hw.chartGradient f e (e.val x)) = 0)
    (u : FunC) (hu : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, ℂ) u)
    (hl : MemLp (u : X → ℂ) 2 (hw.measureOfVolume Ω)) :
    let μ := hw.measureOfVolume Ω
    (∫ x, conj (u x) * (S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)) ∂μ) = 0 := by
  intro μ
  let : μ.IsOpenPosMeasure := hw.measureOfVolume_isOpenPosMeasure_of_sigmaCompact Ω
  let T (t : {v : FunC // HasCompactSupport (v : X → ℂ)}) := hw.fiberLaplacian Ω t.val
  have hT (t) : MemLp (T t) 2 μ :=
    (hw.smooth_fiberLaplacian Ω t.val).continuous.memLp_of_hasCompactSupport
      (hw.hasCompactSupport_fiberLaplacian Ω t.property)
  have h₀ (t) : (∫ x, T t x ∂μ) = 0 := by
    let v : FunC := ⟨fun _ ↦ 1, contMDiff_const⟩
    have h := hw.weak_kernel_of_holomorphic Ω v mdifferentiable_const t.val t.property
    simpa only [show ∀ x, v x = 1 from fun _ ↦ rfl, map_one, one_mul] using h
  refine integral_centered_eq_zero_of_nearest_constant T hT h₀ hS ?_ u hl
    (fun t ↦ hw.weak_kernel_of_holomorphic Ω u hu t.val t.property)
  intro p hp ht hmin
  obtain ⟨v, he, hv⟩ := hw.exists_holomorphic_ae_of_compact_fiberLaplacian_tests Ω F
    hF ha.le hg p hp fun t h ↦ ht ⟨t, h⟩
  have hinv (s : ℝ) (hs : s ≤ 0) : ∀ x, v (Φ s x) = v x := by
    let q : FunC := ⟨v ∘ Φ s, v.contMDiff.comp (hr s)⟩
    obtain ⟨hlq, hle⟩ := hw.integral_sq_sub_le_of_gradient_flow f hf Φ hγ hr hc Ω hi S hS hR
      v hv (hp.ae_eq he) hs
    have haeq : (q : X → ℂ) =ᵐ[μ] p := by
      refine hmin q hlq
        (fun t ↦ hw.weak_kernel_of_holomorphic Ω q (hv.comp (hc s)) t.val t.property) ?_
      refine hle.trans_eq (integral_congr_ae ?_)
      exact he.mono fun x hx ↦ by simp only [hx]
    exact congrFun (Measure.eq_of_ae_eq (haeq.trans he) q.contMDiff.continuous
      v.contMDiff.continuous)
  obtain ⟨c, hc'⟩ := constant_of_backward_invariant ha Φ G hG hscale hv hinv
  exact ⟨c, he.mono fun x hx ↦ hx.trans (hc' x)⟩

end LeanGeometry.Kahler.IsPositiveForm
