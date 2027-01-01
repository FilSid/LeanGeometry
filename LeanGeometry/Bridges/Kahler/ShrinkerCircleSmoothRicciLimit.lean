module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciPairings
import LeanGeometry.Bridges.Kahler.ShrinkerCircleFreeSheets
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Convergence of the smooth Ricci pairing under bounded cutoffs -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Filter MeasureTheory
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

open ContinuousAlternatingMap (pairedWedge)
local notation "μ" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

/-- Bounded weights tending to one on the free orbits recover the smooth
Ricci pairing. The weighted tests supply measurability of the integrands. -/
theorem tendsto_smoothRicciPairing_of_smul
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (η : ℕ → 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (φ : ℕ → Q → ℝ) (hφ : ∀ n q, φ n q ∈ Set.Icc (0 : ℝ) 1)
    (hη : ∀ n z, η n z = φ n (C.proj z) • θ z)
    (ht : ∀ z ∈ C.U, orbitStabilizer (C.proj z) = ⊥ →
      Tendsto (fun n ↦ φ n (C.proj z)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ C.smoothRicciPairing (η n)) atTop (𝓝 (C.smoothRicciPairing θ)) := by
  let v := complexFrame (m + 1) ∘ Fin.cast (Eq.symm (add_add_add_comm m 1 m 1))
  let b := v ∘ Fin.cast (Nat.add_comm 2 (m + m))
  let F := fun (ψ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)) (z : E) ↦
    pairedWedge μ (μ).continuous₂ (C.reducedRicci z) (ψ z) b
  have hi (ψ) : Integrable (F ψ) :=
    (C.integral_neg_log_det_reducedMatrix_smul_testDDC C ψ v).2.1
  have he (n z) : F (η n) z = φ n (C.proj z) • F θ z := by
    simp only [F, hη, ContinuousAlternatingMap.pairedWedge_smul_right,
      ContinuousAlternatingMap.smul_apply]
  have hlim : Tendsto (fun n ↦ ∫ z, F (η n) z) atTop (𝓝 (∫ z, F θ z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖F θ z‖)
      (fun n ↦ (hi (η n)).aestronglyMeasurable) (hi θ).norm ?_ ?_
    · intro n
      filter_upwards with z
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ n _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφ n _).2
    filter_upwards [C.ae_orbitStabilizer_proj_eq_bot] with z hz
    simp_rw [he]
    by_cases hu : z ∈ C.U
    · simpa only [one_smul] using (ht z hu (hz hu)).smul_const (F θ z)
    have ho : z ∉ C.liftedOverlap C := fun h ↦ hu h.1
    have hzero : F θ z = 0 := by simp [F, θ.zero_on_compl ho]
    simp only [hzero, smul_zero]
    exact tendsto_const_nhds
  exact hlim.const_smul (Nat.card H : ℝ)⁻¹

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
