module

public import LeanGeometry.Bridges.Kahler.ConeVolume
public import LeanGeometry.Geometry.Kahler.ProductScalar
public import LeanGeometry.Geometry.Kahler.RicciShrinker
import LeanGeometry.Bridges.Kahler.DriftMoment
import LeanGeometry.Bridges.Kahler.ShrinkerProper
import LeanGeometry.Geometry.Kahler.GradientComposition
import LeanGeometry.Geometry.Kahler.ShrinkerDrift
import Mathlib.Tactic.Linarith

/-! # Laplace integrability of the shrinker potential

Apply the linear drift estimate to the original potential with weight
exp(−u(f + b)). Both the scalar curvature and the squared gradient are
nonnegative, so the Hamilton identity gives a drift slope of 2a min(u, 1).
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Filter
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- The Laplace transform of any shifted shrinker potential and its first
moment are absolutely convergent at all positive parameters. -/
theorem IsKahlerRicciShrinker.integrable_exp_neg_mul_add (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ x, 0 ≤ hs.positive.scalar x) (b : ℝ) {u : ℝ} (hu : 0 < u) :
    Integrable (fun x ↦ Real.exp (-u * (f x + b)))
      (riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hs.positive)) ∧
    Integrable (fun x ↦ (f x + b) * Real.exp (-u * (f x + b)))
      (riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hs.positive)) := by
  let g := fun s : ℝ ↦ u * (s + b)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (contDiff_id.add contDiff_const)
  let G : FunR := ⟨g ∘ f, hg.comp_contMDiff f.contMDiff⟩
  let r := min u 1
  have hr : 0 < r := lt_min hu one_pos
  have ha := hs.scale_pos
  obtain ⟨C, hC⟩ := hs.positive.hamilton_identity hs.equation hs.holomorphic
  have hL (x : X) : (1 : FunR) x * hs.positive.driftLaplacian G f x +
      hs.positive.gradientPair 1 f x ≤ (2 * a * n - r * C - 2 * a * r * f x) * (1 : FunR) x := by
    have hd : HasDerivAt g u (f x) := by
      simpa only [mul_one] using (((hasDerivAt_id' (f x)).add_const b).const_mul u)
    have h₁ := hs.positive.gradientPair_comp_left f f G (EventuallyEq.refl _ _) hd
    have h₂ := hs.positive.gradientPair_comp_left f f 1 (EventuallyEq.refl _ _)
      (hasDerivAt_const (f x) (1 : ℝ))
    have he := hs.positive.driftLaplacian_self_of_soliton hs.equation x
    rw [IsPositiveForm.driftLaplacian, hs.positive.gradientPair_self] at he
    rw [show (1 : FunR) x = 1 from rfl, one_mul, mul_one, h₂, zero_mul, add_zero,
      IsPositiveForm.driftLaplacian, h₁, hs.positive.gradientPair_self]
    have h₃ := mul_le_mul_of_nonneg_right (show r ≤ u from min_le_left _ _)
      (hs.positive.gradientSq_nonneg f x)
    have h₄ := mul_le_mul_of_nonneg_right (show r ≤ 1 from min_le_right _ _) (hR x)
    linarith only [he, h₃, h₄, congrArg (fun t : ℝ ↦ r * t) (hC x)]
  obtain ⟨hi, hj, -⟩ := hs.positive.integrable_of_linear_drift G f 1
    (hs.isCompact_sublevel hR) (fun _ ↦ zero_le_one) (by positivity) hL
  have hm : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-G x))) :=
    G.contMDiff.continuous.neg.rexp.measurable.ennreal_ofReal
  have hweight (x : X) : (ENNReal.ofReal (Real.exp (-G x))).toReal =
      Real.exp (-u * (f x + b)) := by
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, neg_mul]
    rfl
  have h₁ : Integrable (fun _ : X ↦ (1 : ℝ)) (hs.positive.weightedVolume G) := hi
  have h₂ : Integrable (fun x ↦ f x + b) (hs.positive.weightedVolume G) := by
    have hf : Integrable (⇑f) (hs.positive.weightedVolume G) := by
      simpa only [show ∀ x : X, (1 : FunR) x = 1 from fun _ ↦ rfl, mul_one] using hj
    have hb : Integrable (fun _ : X ↦ b) (hs.positive.weightedVolume G) := by
      simpa only [mul_one] using h₁.const_mul b
    exact hf.add hb
  rw [IsPositiveForm.weightedVolume,
    integrable_withDensity_iff hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h₁ h₂
  simpa only [hweight, one_mul] using And.intro h₁ h₂

/-- The same Laplace integrability for the volume of the Kähler form. -/
theorem IsKahlerRicciShrinker.integrable_exp_neg_mul_add_measureOfVolume
    (hs : IsKahlerRicciShrinker w f a) (hR : ∀ x, 0 ≤ hs.positive.scalar x) (b : ℝ)
    {u : ℝ} (hu : 0 < u) :
    Integrable (fun x ↦ Real.exp (-u * (f x + b))) (hs.positive.measureOfVolume hs.positive.volume) ∧
    Integrable (fun x ↦ (f x + b) * Real.exp (-u * (f x + b)))
      (hs.positive.measureOfVolume hs.positive.volume) := by
  rw [hs.positive.measureOfVolume_volume]
  exact hs.integrable_exp_neg_mul_add hR b hu

end LeanGeometry.Kahler
