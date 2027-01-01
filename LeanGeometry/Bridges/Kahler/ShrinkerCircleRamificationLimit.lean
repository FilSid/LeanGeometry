module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciPairings
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Removing cutoffs in the normalized ramification pairing -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction MeasureTheory Filter Set
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

/-- It suffices that the weights tend to one almost everywhere on each
reflecting hyperplane inside the slice. The tests themselves supply
measurability of all the tangential integrands. -/
theorem tendsto_ramificationPairing_of_smul
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (η : ℕ → 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (φ : ℕ → Q → ℝ) (hφ : ∀ n q, φ n q ∈ Icc 0 1)
    (he : ∀ n z, η n z = φ n (C.proj z) • θ z)
    (hl : letI := C.finite
          let B := ramificationCoordinates C.ρ C.injective
          ∀ d, ∀ᵐ p : Fin m → ℂ, ((B d).tangentEquiv.symm p : E) ∈ C.U →
            Tendsto (fun n ↦ φ n (C.proj ((B d).tangentEquiv.symm p : E))) atTop (𝓝 1)) :
    Tendsto (fun n ↦ C.ramificationPairing (η n)) atTop (𝓝 (C.ramificationPairing θ)) := by
  let := C.finite
  let B := ramificationCoordinates C.ρ C.injective
  unfold ramificationPairing
  refine tendsto_const_nhds.smul (tendsto_finsetSum _ fun d _ ↦ tendsto_const_nhds.smul ?_)
  let A := fun p : Fin m → ℂ ↦ ((B d).tangentEquiv.symm p : E)
  let v := A ∘ complexFrame m
  have hi (ψ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)) :
      Integrable (fun p ↦ ψ (A p) v) :=
    (integral_log_normSq_ramificationProduct_smul_testDDC C.ρ B ψ).2.1 d
  refine tendsto_integral_of_dominated_convergence (fun p ↦ ‖θ (A p) v‖)
    (fun n ↦ (hi (η n)).aestronglyMeasurable) (hi θ).norm ?_ ?_
  · intro n
    filter_upwards with p
    change ‖η n (A p) v‖ ≤ ‖θ (A p) v‖
    rw [he, ContinuousAlternatingMap.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hφ n _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ n _).2
  filter_upwards [hl d] with p hp
  change Tendsto (fun n ↦ η n (A p) v) atTop (𝓝 (θ (A p) v))
  simp only [he, ContinuousAlternatingMap.smul_apply]
  by_cases hz : A p ∈ C.U
  · simpa only [one_smul] using (hp hz).smul (tendsto_const_nhds (x := θ (A p) v))
  have hzero : θ (A p) = 0 := θ.zero_on_compl (fun h ↦ hz h.1)
  have hv : θ (A p) v = 0 := congrArg (fun f : E [⋀^Fin (m + m)]→L[ℝ] ℂ ↦ f v) hzero
  simp only [hv, smul_zero]
  exact tendsto_const_nhds

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
