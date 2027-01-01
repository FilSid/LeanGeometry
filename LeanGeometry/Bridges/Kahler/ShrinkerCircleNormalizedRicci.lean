module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciPairings

/-! # The normalized weak Ricci formula on a circle quotient chart -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction MeasureTheory
open scoped Manifold ContDiff Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

open ContinuousAlternatingMap (pairedWedge)
local notation "μ" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

/-- After division by the stabilizer order, the logarithmic integral on a
circle chart is the smooth Ricci pairing plus 2π times the ramification pairing. -/
theorem inv_card_smul_integral_log_ramificationDensity_eq_pairings
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)) :
    letI := C.finite
    let B := ramificationCoordinates C.ρ C.injective
    let v := complexFrame (m + 1) ∘ Fin.cast (Eq.symm (add_add_add_comm m 1 m 1))
    let L := fun z ↦ Real.log (C.ramificationDensity (C.proj z)) •
      testDDC (C.liftedOverlap C) (m + m) θ z v
    let M := fun z ↦ pairedWedge μ (μ).continuous₂ (C.reducedRicci z) (θ z)
      (v ∘ Fin.cast (Nat.add_comm 2 (m + m)))
    let R := fun d (p : Fin m → ℂ) ↦ θ ((B d).tangentEquiv.symm p : E)
      (fun i ↦ ((B d).tangentEquiv.symm (complexFrame m i) : E))
    Integrable L ∧ Integrable M ∧ (∀ d, Integrable (R d)) ∧
      (Nat.card H : ℝ)⁻¹ • (∫ z, L z) =
        C.smoothRicciPairing θ + (2 * Real.pi) • C.ramificationPairing θ := by
  let := C.finite
  intro B v L M R
  obtain ⟨hl, hm, hr, he⟩ :=
    C.integral_log_ramificationDensity_smul_testDDC_reducedRicci C hh hp θ
  refine ⟨hl, hm, hr, ?_⟩
  rw [he, smul_add, smul_comm (Nat.card H : ℝ)⁻¹ (2 * Real.pi)]
  rfl

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
