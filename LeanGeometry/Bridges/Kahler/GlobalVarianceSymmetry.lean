module

public import LeanGeometry.Bridges.Kahler.GlobalVarianceRotation
public import LeanGeometry.Geometry.Kahler.GlobalVarianceContraction
import LeanGeometry.Geometry.Kahler.GradientCartan
import LeanGeometry.Geometry.Kahler.PotentialCutoff

/-! # Symmetry for a holomorphic gradient evolution

Multiplying the imaginary part of a correlation by a potential cutoff
gives a compact test for the rotated gradient. If the rotated derivative
is i times the time derivative, integration forces symmetry in time.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Set Filter MeasureTheory Complex
open scoped Manifold ContDiff ComplexConjugate Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

private theorem correlation_deriv {f g : V → ℂ} {z v : V} {p q : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hp : fderiv ℝ f z v = I * p) (hq : fderiv ℝ g z v = I * q) :
    fderiv ℝ (fun y ↦ -(conj (f y) * g y).im) z v =
      (conj p * g z - conj (f z) * q).re := by
  have h := (conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf.hasFDerivAt).mul hg.hasFDerivAt
  have hd := (imCLM.hasFDerivAt.comp z h).neg
  erw [hd.fderiv]
  change -(conj (f z) * fderiv ℝ g z v + g z * conj (fderiv ℝ f z v)).im = _
  rw [hp, hq, map_mul, conj_I, neg_mul]
  simp only [mul_im, mul_re, neg_im, neg_re, add_im, sub_re, I_re, I_im]
  ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem integral_symmetric_derivative (hw : IsPositiveForm w) (f : FunR)
    (Ω : PositiveVolume n X) [IsFiniteMeasure (hw.measureOfVolume Ω)]
    (hi : ∀ x, let e := achart V x
      fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) (e.val x)
        (I • hw.chartGradient f e (e.val x)) = 0)
    (a b : FunC) (p q : X → ℂ)
    (hp : ∀ x, let e := achart V x
      fderiv ℝ (a ∘ e.val.symm) (e.val x) (I • hw.chartGradient f e (e.val x)) = I * p x)
    (hq : ∀ x, let e := achart V x
      fderiv ℝ (b ∘ e.val.symm) (e.val x) (I • hw.chartGradient f e (e.val x)) = I * q x)
    {ρ : ℝ → ℝ} (hr : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport (ρ ∘ f)) :
    (∫ x, ρ (f x) * (conj (p x) * b x - conj (a x) * q x).re ∂(hw.measureOfVolume Ω)) = 0 := by
  let χ : FunR := ⟨_, hr.comp_contMDiff f.contMDiff⟩
  have hm : ContDiff ℝ ∞ (fun z : ℂ × ℂ ↦ -(conj z.1 * z.2).im) :=
    (imCLM.contDiff.comp ((conjCLE.toContinuousLinearMap.contDiff.comp contDiff_fst).mul
      contDiff_snd)).neg
  let r : FunR := ⟨_, hm.comp_contMDiff (a.contMDiff.prodMk_space b.contMDiff)⟩
  have ht : HasCompactSupport (χ * r : X → ℝ) := hc.mul_right
  refine Eq.trans (integral_congr_ae ?_) (hw.integral_rotated_gradient_eq_zero f Ω hi (χ * r) ht)
  refine ae_of_all _ fun x ↦ ?_
  let e := achart V x
  let v := I • hw.chartGradient f e (e.val x)
  have hx : x ∈ e.val.source := mem_chart_source V x
  have hz := e.val.map_source hx
  have hχ : fderiv ℝ (χ ∘ e.val.symm) (e.val x) v = 0 := by
    change fderiv ℝ (ρ ∘ f ∘ e.val.symm) (e.val x) v = 0
    rw [fderiv_comp _ (hr.differentiable (by simp) _) ((smooth_in_chart f e hz).differentiableAt
      (by simp)), ContinuousLinearMap.comp_apply, show v = I • hw.chartGradient f e (e.val x) from rfl,
      hw.chartGradient_rotated_zero f e hz, map_zero]
  have h := correlation_deriv ((smooth_complex_in_chart a e hz).differentiableAt (by simp))
    ((smooth_complex_in_chart b e hz).differentiableAt (by simp)) (hp x) (hq x)
  change fderiv ℝ (r ∘ e.val.symm) (e.val x) v =
    (conj (p x) * b (e.val.symm (e.val x)) - conj (a (e.val.symm (e.val x))) * q x).re at h
  rw [e.val.left_inv hx] at h
  change _ = fderiv ℝ ((χ ∘ e.val.symm) * (r ∘ e.val.symm)) (e.val x) v
  rw [fderiv_mul ((smooth_in_chart χ e hz).differentiableAt (by simp))
    ((smooth_in_chart r e hz).differentiableAt (by simp))]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hχ, h, mul_zero, add_zero,
    Function.comp_apply, e.val.left_inv hx]
  rfl

/-- Backward L² contraction when the angular derivative is the imaginary
multiple of the time derivative and the family is locally bounded backwards. -/
theorem integral_sq_le_of_gradient_rotation (hw : IsPositiveForm w) (f : FunR)
    (hf : ∀ c, IsCompact {x | f x ≤ c})
    (Ω : PositiveVolume n X) [IsFiniteMeasure (hw.measureOfVolume Ω)]
    (hi : ∀ x, let e := achart V x
      fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) (e.val x)
        (I • hw.chartGradient f e (e.val x)) = 0)
    (A : ℝ → FunC) (B : ℝ → X → ℂ)
    (hA : Continuous (fun z : ℝ × X ↦ A z.1 z.2))
    (hB : Continuous (Function.uncurry B))
    (hd : ∀ t x, HasDerivAt (fun s ↦ A s x) (B t x) t)
    (hp : ∀ t x, let e := achart V x
      fderiv ℝ (A t ∘ e.val.symm) (e.val x) (I • hw.chartGradient f e (e.val x)) = I * B t x)
    (hb : ∀ K : Set X, IsCompact K → ∃ C : ℝ, ∀ t ≤ 0, ∀ x ∈ K, ‖A t x‖ ≤ C)
    (ha : MemLp (A 0 : X → ℂ) 2 (hw.measureOfVolume Ω)) {s : ℝ} (hs : s ≤ 0) :
    let μ := hw.measureOfVolume Ω
    MemLp (A s : X → ℂ) 2 μ ∧ (∫ x, ‖A s x‖ ^ 2 ∂μ) ≤ ∫ x, ‖A 0 x‖ ^ 2 ∂μ := by
  let ρ (j : ℕ) (v : ℝ) := Real.smoothTransition (j + 1 - v)
  let χ (j : ℕ) := ρ j ∘ f
  have hr (j : ℕ) : ContDiff ℝ ∞ (ρ j) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hc (j : ℕ) : HasCompactSupport (χ j) := by
    refine HasCompactSupport.of_support_subset_isCompact (hf (j + 1)) ?_
    intro x hx
    exact le_of_not_gt fun h ↦ hx (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le))
  refine integral_sq_le_of_symmetric_derivative (A := fun t x ↦ A t x) hA hB hd ha χ
    (fun j ↦ (hr j).continuous.comp f.contMDiff.continuous) hc
    (fun _ _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    ?_ (fun j ↦ hb _ (hc j))
    (fun j s t ↦ hw.integral_symmetric_derivative f Ω hi (A s) (A t) _ _ (hp s) (hp t)
      (hr j) (hc j)) hs
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (f x))] with j hj
  exact (Real.smoothTransition.one_of_one_le (by linarith only [hj] : 1 ≤ j + 1 - f x)).symm

end LeanGeometry.Kahler.IsPositiveForm
