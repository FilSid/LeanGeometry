module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciPairings

/-! # The reduced Ricci identity paired with a complementary form -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction MeasureTheory Filter Set
open scoped Manifold ContDiff Distributions
open ContinuousAlternatingMap (pairedWedge)

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "μ" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

/-- Pair the level variation and the pullback of the quotient correction
with a complementary field, normalized by the order of the chart group. -/
@[expose] noncomputable def reductionPairing (a : ℝ) (ψ : Q → ℝ)
    (θ : E → E [⋀^Fin (m + m)]→L[ℝ] ℂ) : ℂ :=
  let W := fun z : E ↦ a • C.reducedForm t z -
    (a * t) • deriv (fun r ↦ C.reducedForm r z) t + localDDC (n := m + 1) (ψ ∘ C.proj) z
  let v := complexFrame (m + 1) ∘ Fin.cast (Eq.symm (add_add_add_comm m 1 m 1))
  let b := v ∘ Fin.cast (Nat.add_comm 2 (m + m))
  (Nat.card H : ℝ)⁻¹ • ∫ z, pairedWedge μ (μ).continuous₂ (W z) (θ z) b

/-- On a chart satisfying the reduced Ricci identity, the full expression
is integrable against every test and gives the smooth Ricci pairing. -/
theorem integrable_and_reductionPairing_eq_smoothRicciPairing (a : ℝ) (ψ : Q → ℝ)
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (he : ∀ z ∈ C.U, C.reducedRicci z = a • C.reducedForm t z -
      (a * t) • deriv (fun r ↦ C.reducedForm r z) t + localDDC (n := m + 1) (ψ ∘ C.proj) z) :
    let W := fun z : E ↦ a • C.reducedForm t z -
      (a * t) • deriv (fun r ↦ C.reducedForm r z) t + localDDC (n := m + 1) (ψ ∘ C.proj) z
    let v := complexFrame (m + 1) ∘ Fin.cast (Eq.symm (add_add_add_comm m 1 m 1))
    let b := v ∘ Fin.cast (Nat.add_comm 2 (m + m))
    Integrable (fun z ↦ pairedWedge μ (μ).continuous₂ (W z) (θ z) b) ∧
      C.reductionPairing a ψ θ = C.smoothRicciPairing θ := by
  intro W v b
  have h : (fun z ↦ pairedWedge μ (μ).continuous₂ (W z) (θ z) b) =ᵐ[MeasureTheory.volume]
      fun z ↦ pairedWedge μ (μ).continuous₂ (C.reducedRicci z) (θ z) b := by
    refine Eventually.of_forall fun z ↦ ?_
    change pairedWedge μ (μ).continuous₂ (W z) (θ z) b =
      pairedWedge μ (μ).continuous₂ (C.reducedRicci z) (θ z) b
    by_cases hz : z ∈ C.U
    · rw [show C.reducedRicci z = W z from he z hz]
    have hθ : θ z = 0 := θ.zero_on_compl (fun h ↦ hz h.1)
    rw [hθ, ContinuousAlternatingMap.pairedWedge_zero_right,
      ContinuousAlternatingMap.pairedWedge_zero_right]
  exact ⟨(C.integral_neg_log_det_reducedMatrix_smul_testDDC C θ v).2.1.congr h.symm,
    congrArg ((Nat.card H : ℝ)⁻¹ • ·) (integral_congr_ae h)⟩

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
