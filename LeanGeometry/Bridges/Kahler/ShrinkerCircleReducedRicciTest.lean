module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciTestForm

/-! # The reduced Ricci form and the ramification contribution on an overlap -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MeasureTheory
open scoped Manifold ContDiff ComplexOrder Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)

open ContinuousAlternatingMap (pairedWedge)
local notation "μ" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

/-- On the overlap, the negative logarithm of the reduced determinant has
weak complex Hessian equal to the smooth reduced Ricci form. -/
theorem integral_neg_log_det_reducedMatrix_smul_testDDC {k : ℕ}
    (η : 𝓓(C.liftedOverlap D, E [⋀^Fin k]→L[ℝ] ℂ)) (v : Fin (k + 2) → E) :
    let L := fun z ↦ (-Real.log (C.reducedMatrix z).det.re) •
      testDDC (C.liftedOverlap D) k η z v
    let M := fun z ↦ pairedWedge μ (μ).continuous₂ (C.reducedRicci z) (η z)
      (v ∘ Fin.cast (Nat.add_comm 2 k))
    Integrable L ∧ Integrable M ∧ (∫ z, L z) = ∫ z, M z := by
  refine integral_smul_testDDC_eq_integral_pairedWedge
    (f := fun z ↦ -Real.log (C.reducedMatrix z).det.re) (W := C.reducedRicci) ?_ η v
  intro φ a b
  have hd : ContDiffOn ℝ 2 (fun z ↦ Real.log (C.reducedMatrix z).det.re)
      (C.U : Set (Fin (m + 2 - 1) → ℂ)) := fun _ hz ↦
    ((C.contDiffAt_log_det_reducedMatrix hz).of_le (by simp)).contDiffWithinAt
  obtain ⟨hi, hj, he⟩ := integral_mul_localDDC_of_contDiffOn C.isOpen_U hd
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (fun _ hz ↦ (φ.tsupport_subset hz).1) a b
  simp only [reducedRicci, ContinuousAlternatingMap.neg_apply, mul_neg, neg_mul, integral_neg]
  exact ⟨hi.neg, hj.neg, congrArg Neg.neg he⟩

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

/-- After lifting either logarithmic density to the first chart, its pairing
is the sum of the reduced Ricci integral and the integrals over the reflecting
hyperplanes with their ramification multiplicities. -/
theorem integral_log_ramificationDensity_smul_testDDC_reducedRicci
    (η : 𝓓(C.liftedOverlap D, E [⋀^Fin (m + m)]→L[ℝ] ℂ)) :
    letI := C.finite
    let B := ramificationCoordinates C.ρ C.injective
    let v := complexFrame (m + 1) ∘ Fin.cast (Eq.symm (add_add_add_comm m 1 m 1))
    let L := fun z ↦ Real.log (D.ramificationDensity (C.proj z)) •
      testDDC (C.liftedOverlap D) (m + m) η z v
    let M := fun z ↦ pairedWedge μ (μ).continuous₂ (C.reducedRicci z) (η z)
      (v ∘ Fin.cast (Nat.add_comm 2 (m + m)))
    let R := fun d (p : Fin m → ℂ) ↦ η ((B d).tangentEquiv.symm p : E)
      (fun i ↦ ((B d).tangentEquiv.symm (complexFrame m i) : E))
    Integrable L ∧ Integrable M ∧ (∀ d, Integrable (R d)) ∧
      (∫ z, L z) = (∫ z, M z) + (2 * Real.pi) •
        ∑ d, ((Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ) - 1) • ∫ p, R d p := by
  let := C.finite
  intro B v L M R
  obtain ⟨-, hl, he⟩ := C.integral_log_ramificationDensity_smul_testDDC_eq D hh hp η v
  obtain ⟨hr, hi, hx⟩ := integral_log_normSq_ramificationProduct_smul_testDDC C.ρ B η
  obtain ⟨hg, hw', hy⟩ := C.integral_neg_log_det_reducedMatrix_smul_testDDC D η v
  refine ⟨hl, hw', hi, he.trans ?_⟩
  exact (integral_congr_ae (C.log_ramificationDensity_smul_testDDC_ae_eq D hh hp η v)).trans
    ((integral_add hg hr).trans (congrArg₂ (· + ·) hy hx))

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
