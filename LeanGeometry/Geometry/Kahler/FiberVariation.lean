module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Ring

/-! # First and second moments of a transported fiber measure

Write the time derivative of the positive density as -2 S ρ, with
the constant normalization absorbed into S. The derivative of any
centered first moment then involves only the first two moments and
the derivative of S. Compactness provides local domination.
-/

public section
namespace LeanGeometry.Kahler

open Set MeasureTheory Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem slice {g : ℝ → X → ℝ} (hg : Continuous (Function.uncurry g)) (s : ℝ) :
    Continuous (g s) := hg.comp (continuous_const.prodMk continuous_id)

private theorem integral_derivative {u v : ℝ → X → ℝ}
    (hu : Continuous (Function.uncurry u)) (hv : Continuous (Function.uncurry v))
    (hd : ∀ t x, HasDerivAt (fun s ↦ u s x) (v t x) t) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x, u s x ∂μ) (∫ x, v t x ∂μ) t := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := t - 1) (b := t + 1) |>.prod
    (isCompact_univ (X := X))).exists_bound_of_continuousOn hv.continuousOn
  have hI : Icc (t - 1) (t + 1) ∈ 𝓝 t :=
    Icc_mem_nhds (sub_lt_self _ one_pos) (lt_add_one _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := u) (F' := v)
    hI (.of_forall fun s ↦ (slice hu s).aestronglyMeasurable)
    ((slice hu t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (slice hv t).aestronglyMeasurable
    (.of_forall fun x s hs ↦ hC (s,x) ⟨hs,mem_univ x⟩) (integrable_const C)
    (.of_forall fun x s _ ↦ hd s x)).2

/-- On a compact fiber the mass and every fixed centered moment have
the stated time derivatives. The measure is not required to have mass one. -/
theorem hasDerivAt_fiber_moments (μ : Measure X) [IsFiniteMeasure μ]
    (ρ S R : ℝ → X → ℝ) (hρ : Continuous (Function.uncurry ρ))
    (hS : Continuous (Function.uncurry S)) (hR : Continuous (Function.uncurry R))
    (hd : ∀ t x, HasDerivAt (fun s ↦ ρ s x) (-2 * S t x * ρ t x) t)
    (hs : ∀ t x, HasDerivAt (fun s ↦ S s x) (R t x) t) (t m : ℝ) :
    HasDerivAt (fun s ↦ ∫ x, ρ s x ∂μ) (-2 * ∫ x, S t x * ρ t x ∂μ) t ∧
    HasDerivAt (fun s ↦ ∫ x, (S s x - m) * ρ s x ∂μ)
      ((∫ x, R t x * ρ t x ∂μ) - 2 * (∫ x, (S t x - m) ^ 2 * ρ t x ∂μ) -
        2 * m * ∫ x, (S t x - m) * ρ t x ∂μ) t := by
  constructor
  · rw [← integral_const_mul]
    simp_rw [← mul_assoc]
    exact integral_derivative (v := fun t x ↦ -2 * S t x * ρ t x) hρ
      (((continuous_const (y := (-2 : ℝ))).mul hS).mul hρ) hd t
  have h₀ := slice hρ t
  have h₁ := (slice hS t).sub (continuous_const (y := m))
  have h₂ := slice hR t
  have hi {f : X → ℝ} (h : Continuous f) : Integrable f μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₁ : Integrable (fun x ↦ R t x * ρ t x) μ := hi (h₂.mul h₀)
  have hi₂ : Integrable (fun x ↦ 2 * ((S t x - m) ^ 2 * ρ t x)) μ :=
    (hi ((h₁.pow 2).mul h₀)).const_mul 2
  have hi₃ : Integrable (fun x ↦ 2 * m * ((S t x - m) * ρ t x)) μ :=
    (hi (h₁.mul h₀)).const_mul (2 * m)
  have hi₄ : Integrable (fun x ↦ R t x * ρ t x - 2 * ((S t x - m) ^ 2 * ρ t x)) μ :=
    hi₁.sub hi₂
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hi₁ hi₂,
    ← integral_sub hi₄ hi₃]
  let V (s : ℝ) (x : X) := R s x * ρ s x - 2 * ((S s x - m) ^ 2 * ρ s x) -
    2 * m * ((S s x - m) * ρ s x)
  refine integral_derivative (u := fun s x ↦ (S s x - m) * ρ s x) (v := V) ((hS.sub (continuous_const (y := m))).mul hρ) ?_ ?_ t
  · exact ((hR.mul hρ).sub ((continuous_const (y := (2 : ℝ))).mul (((hS.sub (continuous_const (y := m))).pow 2).mul hρ))).sub
      ((continuous_const (y := 2 * m)).mul ((hS.sub (continuous_const (y := m))).mul hρ))
  intro s x
  convert ((hs s x).sub_const m).mul (hd s x) using 1
  dsimp only [V]
  ring

end LeanGeometry.Kahler
