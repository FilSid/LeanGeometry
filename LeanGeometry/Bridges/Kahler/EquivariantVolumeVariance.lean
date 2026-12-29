module

public import LeanGeometry.Bridges.Kahler.EquivariantVolumeCurvature
public import LeanGeometry.Bridges.Kahler.ConeVolume
public import LeanGeometry.Geometry.Kahler.ProductScalar
import LeanGeometry.Bridges.Kahler.EquivariantVolumeFlow
import LeanGeometry.Bridges.Kahler.ShrinkerLaplace
import LeanGeometry.Bridges.Kahler.ShrinkerProper
import LeanGeometry.Bridges.Kahler.GlobalVarianceEstimate
import LeanGeometry.Geometry.Kahler.GradientComposition
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-! # Weighted moments and variance of the rescaled shrinker potential

The positive multiple of the original potential in the finite-time tilt
supplies the zeroth, first and second moments required in the variance
estimate. Orthogonality here is with respect to the full holomorphic
component of the weighted space.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open Filter Set KAWA Real MeasureTheory
open scoped Topology Manifold ContDiff ENNReal ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- The finite rescaled tilt has finite mass, square-integrable score,
and integrable curvature cost at every positive weight parameter. -/
theorem rescaled_tilt_moments (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ x, 0 ≤ hs.positive.scalar x) (b : ℝ)
    (hen : ∀ x, hs.positive.gradientSq f x ≤ 2 * a * (f x + b))
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {s v : ℝ} (hss : 0 ≤ s) (hv : 0 < v) (U Fₛ : FunR) (S : FunC)
    (hU₀ : ∀ x, U x = 2 * Real.exp (-2 * a * s) * (∫ t in 0..s, f (Φ t x) + b))
    (hFₛ : ∀ x, Fₛ x = Real.exp (-2 * a * s) * (f (Φ s x) + b))
    (hS : ∀ x, S x = (Fₛ x : ℂ)) :
    let ε := Real.exp (-2 * a * s)
    let M : FunR := (2 * ε) • (f + ContMDiffMap.const b) + a • U
    let Ω := scaleVolume hs.positive.volume ((-v) • M)
    let μ := hs.positive.measureOfVolume Ω
    IsFiniteMeasure μ ∧ MemLp (S : X → ℂ) 2 μ ∧
      Integrable (fun x ↦ Fₛ x / v) μ ∧ ∀ x, 0 ≤ Fₛ x / v := by
  intro ε M Ω μ
  let hw := hs.positive
  let F : FunR := f + ContMDiffMap.const b
  let d := v * ε
  have he : 0 < ε := Real.exp_pos _
  have hd : 0 < d := mul_pos hv he
  have hFn (x : X) : 0 ≤ F x :=
    (mul_nonneg_iff_of_pos_left (mul_pos zero_lt_two hs.scale_pos)).mp
      ((hw.gradientSq_nonneg f x).trans (hen x))
  have hFₛb (x : X) : 0 ≤ Fₛ x ∧ Fₛ x ≤ F x := by
    rw [hFₛ]
    refine ⟨mul_nonneg he.le (hFn (Φ s x)), ?_⟩
    have h := antitone_rescaled_of_speed hw Φ hγ b hen x hss
    change rexp (-2 * a * s) * (f (Φ s x) + b) ≤ f x + b
    simpa only [mul_zero, Real.exp_zero, one_mul, Φ.map_zero_apply] using h
  have hUₙ (x : X) : 0 ≤ U x := by
    rw [hU₀]
    exact mul_nonneg (mul_nonneg zero_le_two he.le)
      (intervalIntegral.integral_nonneg hss (fun t _ ↦ hFn (Φ t x)))
  let W : FunR := (-v) • M
  let μ₀ := hw.measureOfVolume hw.volume
  have hW (x : X) : Real.exp (W x) ≤ Real.exp (-(2 * d) * F x) := by
    apply Real.exp_le_exp.mpr
    change -v * ((2 * ε) * F x + a * U x) ≤ -(2 * d) * F x
    calc
      _ ≤ -v * ((2 * ε) * F x) := mul_le_mul_of_nonpos_left
        (le_add_of_nonneg_right (mul_nonneg hs.scale_pos.le (hUₙ x))) (neg_nonpos.mpr hv.le)
      _ = _ := by unfold d; ring
  have hW' (x : X) : Real.exp (W x) ≤ Real.exp (-d * F x) :=
    (hW x).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hd.le]) (hFn x)))
  obtain ⟨hi₀,hi₁⟩ := hs.integrable_exp_neg_mul_add_measureOfVolume hR b hd
  change Integrable (fun x ↦ rexp (-d * F x)) μ₀ at hi₀
  change Integrable (fun x ↦ F x * rexp (-d * F x)) μ₀ at hi₁
  have hΩ : μ = μ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (W x))) :=
    hw.measureOfVolume_scaleVolume hw.volume W
  have hWc : Continuous (fun x ↦ Real.exp (W x)) := W.contMDiff.continuous.rexp
  have hm : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (W x))) := hWc.measurable.ennreal_ofReal
  have heq (g : X → ℝ) : Integrable g μ ↔ Integrable (fun x ↦ g x * Real.exp (W x)) μ₀ := by
    rw [hΩ, integrable_withDensity_iff hm (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  refine ⟨?_, ?_, ?_, fun x ↦ div_nonneg (hFₛb x).1 hv.le⟩
  · apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
    rw [heq]
    simp only [one_mul]
    exact hi₀.mono' hWc.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hW' x)
  · apply (memLp_two_iff_integrable_sq_norm S.contMDiff.continuous.aestronglyMeasurable).mpr
    rw [heq]
    apply (hi₁.const_mul d⁻¹).mono' ((S.contMDiff.continuous.norm.pow 2).mul hWc).aestronglyMeasurable
    refine .of_forall fun x ↦ ?_
    change ‖(‖S x‖ ^ 2) * Real.exp (W x)‖ ≤ _
    simp only [hS, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hFₛb x).1,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have hb : d * F x ≤ Real.exp (d * F x) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hl : F x * Real.exp (-d * F x) ≤ d⁻¹ := by
      apply le_of_mul_le_mul_right _ hd
      rw [inv_mul_cancel₀ hd.ne']
      have hh := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-d * F x)).le
      rw [← Real.exp_add, show d * F x + -d * F x = 0 by ring, Real.exp_zero] at hh
      calc
        F x * rexp (-d * F x) * d = (d * F x) * rexp (-d * F x) := by ring
        _ ≤ 1 := hh
    calc
      Fₛ x ^ 2 * Real.exp (W x) ≤ F x ^ 2 * Real.exp (-(2 * d) * F x) :=
        mul_le_mul (pow_le_pow_left₀ (hFₛb x).1 (hFₛb x).2 2) (hW x) (Real.exp_pos _).le (sq_nonneg _)
      _ = (F x * Real.exp (-d * F x)) * (F x * Real.exp (-d * F x)) := by
        rw [show -(2 * d) * F x = (-d * F x) + (-d * F x) by ring, Real.exp_add]
        ring
      _ ≤ d⁻¹ * (F x * Real.exp (-d * F x)) :=
        mul_le_mul_of_nonneg_right hl (mul_nonneg (hFn x) (Real.exp_pos _).le)
  · rw [heq]
    apply (hi₁.const_mul v⁻¹).mono'
      ((Fₛ.contMDiff.continuous.div_const v).mul hWc).aestronglyMeasurable
    refine .of_forall fun x ↦ ?_
    change ‖Fₛ x / v * Real.exp (W x)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (hFₛb x).1 hv.le) (Real.exp_pos _).le),
      ← mul_assoc, ← div_eq_inv_mul]
    exact mul_le_mul (div_le_div_of_nonneg_right (hFₛb x).2 hv.le) (hW' x) (Real.exp_pos _).le
      (div_nonneg (hFn x) hv.le)

/-- Under holomorphic orthogonality, the unnormalized variance of the
finite rescaled potential is bounded by the integral of `Fₛ / v`. -/
theorem variance_rescaled_tilt_le_of_orthogonal (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ y,
      0 ≤ hs.positive.ricci.val e z ![y,Complex.I • y])
    (b : ℝ) (hen : ∀ x, hs.positive.gradientSq f x ≤ 2 * a * (f x + b))
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    {s v : ℝ} (hss : 0 ≤ s) (hv : 0 < v) (hvs : 2 * v * Real.exp (-2 * a * s) ≤ 1)
    (U Fₛ : FunR) (S : FunC)
    (hU₀ : ∀ x, U x = 2 * Real.exp (-2 * a * s) * (∫ t in 0..s, f (Φ t x) + b))
    (hFₛ : ∀ x, Fₛ x = Real.exp (-2 * a * s) * (f (Φ s x) + b))
    (hS : ∀ x, S x = (Fₛ x : ℂ))
    (ho : let ε := Real.exp (-2 * a * s)
      let M : FunR := (2 * ε) • (f + ContMDiffMap.const b) + a • U
      let Ω := scaleVolume hs.positive.volume ((-v) • M)
      let μ := hs.positive.measureOfVolume Ω
      ∀ g : X → ℂ, MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, ℂ) g → MemLp g 2 μ →
        (∫ x, conj (g x) * (S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)) ∂μ) = 0) :
    let ε := Real.exp (-2 * a * s)
    let M : FunR := (2 * ε) • (f + ContMDiffMap.const b) + a • U
    let Ω := scaleVolume hs.positive.volume ((-v) • M)
    let μ := hs.positive.measureOfVolume Ω
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ ∫ x, Fₛ x / v ∂μ := by
  intro ε M Ω μ
  let hw := hs.positive
  let F : FunR := f + ContMDiffMap.const b
  have hR₀ := hw.scalar_nonneg_of_ricci_nonneg hR
  obtain ⟨hfinite,hLp,hcost,hn⟩ := hs.rescaled_tilt_moments hR₀ b hen Φ hγ hss hv U Fₛ S hU₀ hFₛ hS
  let : IsFiniteMeasure μ := hfinite
  have hgeom (x : X) :=
    hs.rescaled_tilt_curvature hR b hen Φ hγ hreg s hv hvs U Fₛ S hU₀ hFₛ hS (achart V x) _
      ((achart V x).val.map_source (mem_chart_source V x))
  have hFc (r : ℝ) : IsCompact {x | F x ≤ r} := by
    rw [show {x | F x ≤ r} = {x | f x ≤ r - b} from Set.ext fun x ↦ by
      change f x + b ≤ r ↔ _
      exact le_sub_iff_add_le.symm]
    exact hs.isCompact_sublevel hR₀ _
  have hg (x : X) : hw.gradientSq F x ≤ 2 * a * F x := by
    have he (p : FunR) : hw.gradientPair F p x = hw.gradientPair f p x := by
      simpa only [one_mul] using hw.gradientPair_comp_left f p F (EventuallyEq.refl _ _)
        ((hasDerivAt_id' (f x)).add_const b)
    rw [← hw.gradientPair_self, he F, hw.gradientPair_comm f F, he f, hw.gradientPair_self]
    exact hen x
  refine hw.variance_le_of_curvature_slope_orthogonal Ω F hFc hs.scale_pos.le hg S hLp ho
    (fun x ↦ Fₛ x / v) hcost hn (fun x ↦ (hgeom x).1) ?_
  intro x e y
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have h := (hgeom x).2.1 y
  rw [e.val.left_inv hx] at h
  exact h

end LeanGeometry.Kahler.IsKahlerRicciShrinker
