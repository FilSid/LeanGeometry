module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationChange

/-! # The normalized smooth Ricci pairing on a circle quotient chart

Evaluate the exterior product on the complex frame and divide by the
order of the chart stabilizer. The pairing is additive on finite families
of tests supported in the chart.
-/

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
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

open ContinuousAlternatingMap (pairedWedge)
local notation "μ" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

/-- The smooth reduced Ricci form paired with a complementary field in
the complex orientation, normalized by the chart degree. -/
@[expose] noncomputable def smoothRicciPairing
    (θ : E → E [⋀^Fin (m + m)]→L[ℝ] ℂ) : ℂ :=
  let v := complexFrame (m + 1) ∘ Fin.cast (Eq.symm (add_add_add_comm m 1 m 1))
  let b := v ∘ Fin.cast (Nat.add_comm 2 (m + m))
  (Nat.card H : ℝ)⁻¹ • ∫ z, pairedWedge μ (μ).continuous₂ (C.reducedRicci z) (θ z) b

/-- Finite additivity uses the integrability of each smooth Ricci pairing. -/
theorem smoothRicciPairing_sum {ι : Type*} [Fintype ι]
    (θ : ι → 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)) :
    C.smoothRicciPairing (fun z ↦ ∑ i, θ i z) = ∑ i, C.smoothRicciPairing (θ i) := by
  let v := complexFrame (m + 1) ∘ Fin.cast (Eq.symm (add_add_add_comm m 1 m 1))
  simp only [smoothRicciPairing, ContinuousAlternatingMap.pairedWedge_sum_right,
    ContinuousAlternatingMap.sum_apply]
  rw [integral_finsetSum, Finset.smul_sum]
  exact fun i _ ↦ (C.integral_neg_log_det_reducedMatrix_smul_testDDC C (θ i) v).2.1

/-- Sum the tangential integrals with their ramification multiplicities and
divide by the chart degree. The factor 2π is kept separate. -/
@[expose] noncomputable def ramificationPairing (θ : E → E [⋀^Fin (m + m)]→L[ℝ] ℂ) : ℂ :=
  letI := C.finite
  let B := ramificationCoordinates C.ρ C.injective
  (Nat.card H : ℝ)⁻¹ •
    (∑ d, ((Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ) - 1) •
      ∫ p : Fin m → ℂ, θ ((B d).tangentEquiv.symm p : E)
        (fun i ↦ ((B d).tangentEquiv.symm (complexFrame m i) : E)))

/-- Each test restricts to an integrable field on every reflecting hyperplane,
so the normalized pairing commutes with finite sums. -/
theorem ramificationPairing_sum {ι : Type*} [Fintype ι]
    (θ : ι → 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)) :
    C.ramificationPairing (fun z ↦ ∑ i, θ i z) = ∑ i, C.ramificationPairing (θ i) := by
  let := C.finite
  let B := ramificationCoordinates C.ρ C.injective
  simp only [ramificationPairing, ContinuousAlternatingMap.sum_apply]
  rw [← Finset.smul_sum]
  refine congrArg ((Nat.card H : ℝ)⁻¹ • ·) ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.smul_sum, integral_finsetSum]
  exact fun i _ ↦ (integral_log_normSq_ramificationProduct_smul_testDDC C.ρ B (θ i)).2.1 d

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
