module

public import LeanGeometry.Bridges.Kahler.RamificationTestForm
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationTestForm
import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeakRicci

/-! # The lifted Ricci formula for a test form on an overlap -/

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

variable
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

/-- Against the complex Hessian of a test form on the lifted overlap, the
logarithmic density splits almost everywhere into the smooth potential and
the logarithm of the squared modulus of the full ramification product. -/
theorem log_ramificationDensity_smul_testDDC_ae_eq [T2Space X] {k : ℕ}
    (η : 𝓓(C.liftedOverlap D, E [⋀^Fin k]→L[ℝ] ℂ)) (v : Fin (k + 2) → E) :
    letI := C.finite
    let B := ramificationCoordinates C.ρ C.injective
    let T := fun z ↦ testDDC (C.liftedOverlap D) k η z v
    (fun z ↦ Real.log (C.ramificationDensity (C.proj z)) • T z) =ᵐ[MeasureTheory.volume]
      fun z ↦ (-Real.log (C.reducedMatrix z).det.re) • T z +
        Real.log (Complex.normSq (ramificationProduct C.ρ B z)) • T z := by
  let := C.finite
  intro B T
  filter_upwards [ae_ramificationProduct_ne_zero C.ρ B] with z hn
  by_cases hz : z ∈ C.liftedOverlap D
  · have hd : 0 < (C.reducedMatrix z).det.re :=
      (Complex.pos_iff.mp (C.reducedMatrix_spec hz.1).1.det_pos).1
    rw [C.ramificationDensity_proj hh hp hz.1,
      Real.log_div (Complex.normSq_eq_zero.not.mpr hn) hd.ne', sub_eq_neg_add, add_smul]
  · simp [T, (testDDC (C.liftedOverlap D) k η).zero_on_compl hz]



open ContinuousAlternatingMap (pairedWedge)
local notation "μ" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

/-- Both densities are lifted by the first projection. The smooth term
is in height coordinates on the full chart. The ramification term is the
sum of the integrals of the restricted test form, including intersections. -/
theorem integral_log_ramificationDensity_smul_testDDC [T3Space X]
    {f : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0)
    (η : 𝓓(C.liftedOverlap D, E [⋀^Fin (m + m)]→L[ℝ] ℂ)) :
    letI := C.finite
    let B := ramificationCoordinates C.ρ C.injective
    let v := complexFrame (m + 1) ∘ Fin.cast (Eq.symm (add_add_add_comm m 1 m 1))
    let L := fun z ↦ Real.log (D.ramificationDensity (C.proj z)) •
      testDDC (C.liftedOverlap D) (m + m) η z v
    let W := fun z ↦ a • C.reducedForm t z -
      (a * t) • ((2 : ℝ) • localDDC (fun b : E ↦ C.y (t,b)) z) +
        localDDC (C.ricciCorrection f) z
    let M := fun z ↦ pairedWedge μ (μ).continuous₂ (W z) (η z)
      (v ∘ Fin.cast (Nat.add_comm 2 (m + m)))
    let R := fun d (p : Fin m → ℂ) ↦ η ((B d).tangentEquiv.symm p : E)
      (fun i ↦ ((B d).tangentEquiv.symm (complexFrame m i) : E))
    Integrable L ∧ Integrable M ∧ (∀ d, Integrable (R d)) ∧
      (∫ z, L z) = (∫ z, M z) + (2 * Real.pi) •
        ∑ d, ((Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ) - 1) • ∫ p, R d p := by
  let := C.finite
  intro B v L W M R
  obtain ⟨-, hl, he⟩ := C.integral_log_ramificationDensity_smul_testDDC_eq D hh hp η v
  obtain ⟨hr, hi, hx⟩ := integral_log_normSq_ramificationProduct_smul_testDDC C.ρ B η
  obtain ⟨hg, hw', hy⟩ := integral_smul_testDDC_eq_integral_pairedWedge
    (Ω := C.liftedOverlap D) (f := fun z ↦ -Real.log (C.reducedMatrix z).det.re) (W := W)
    (fun φ ↦ C.integral_neg_log_det_reducedMatrix_mul_localDDC hs hh hf hm
      (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (fun _ hz ↦ (φ.tsupport_subset hz).1))
    η v
  refine ⟨hl, hw', hi, he.trans ?_⟩
  exact (integral_congr_ae (C.log_ramificationDensity_smul_testDDC_ae_eq D hh hp η v)).trans
    ((integral_add hg hr).trans (congrArg₂ (· + ·) hy hx))

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
