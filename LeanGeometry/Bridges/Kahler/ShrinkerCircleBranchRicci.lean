module

public import LeanGeometry.Bridges.Kahler.NormalPowerWeakHessian
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchVolumeMeasure
public import LeanGeometry.Bridges.Kahler.PoincareLelongReflection
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciCorrection
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciRestriction
import Mathlib.Tactic.Ring

/-! # The weak Ricci identity across a branch of the ordinary quotient

Test the logarithm of the coarse volume in the coordinates of the
normal power. The continuous part is evaluated by transfer to the smooth
cover. Its singular part contributes the hyperplane with coefficient
2π(1 − 1/r). The same r counts the sheets in the volume identity.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart

open KAWA Set Filter Complex MulAction MeasureTheory
open scoped ContDiff Manifold Topology ComplexOrder

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1 + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1 + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1 + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1 + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1 + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    {C : hw.CircleQuotientChart u hgen t x} {D : Submodule ℂ (Fin (m + 1) → ℂ)}
    (P : C.BranchPowerChart D)

local notation "V" => (Fin (m + 1) → ℂ)
local notation "r" => (Nat.card (linearFixingSubgroup C.ρ D))

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1 + 1) → ℂ) 𝓘(ℂ, Fin (m + 1 + 1) → ℂ) ω
      fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (q : Chart (m + 1 + 1) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

local notation "q" => P.B.normalPower

include hh hp

theorem locallyIntegrableOn_logVolume :
    LocallyIntegrableOn P.logVolume (q '' P.U) :=
  ((P.continuousOn_logVolumeRemainder hh hp).locallyIntegrableOn
    P.isOpen_image_normalPower.measurableSet).sub
    ((P.B.locallyIntegrable_log_normSq_fst.locallyIntegrableOn _).smul (1 - 1 / (r : ℝ)))

/-- Weak Ricci identity in all pairs of directions on the ordinary power
chart. The field F can use any formula for the lifted Ricci form there. -/
theorem integral_neg_logVolume_mul_localDDC_of_eq
    {F : V → V [⋀^Fin 2]→L[ℝ] ℝ} (hF : ∀ z ∈ P.U, C.reducedRicci z = F z)
    {φ : V → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ q '' P.U) (a b : V) :
    Integrable (fun y ↦ -P.logVolume y * localDDC φ y ![a,b]) ∧
    Integrable (fun z ↦ φ (q z) * F z ![P.B.normalAdjugate z a,P.B.normalAdjugate z b]) ∧
    (∫ y, -P.logVolume y * localDDC φ y ![a,b]) =
      2 * Real.pi * (1 - 1 / (r : ℝ)) * P.B.hyperplaneIntegral φ a b +
        (r : ℝ)⁻¹ * ∫ z, φ (q z) * F z ![P.B.normalAdjugate z a,P.B.normalAdjugate z b] := by
  let := C.finite
  obtain ⟨hl, hr, he⟩ := P.B.integral_mul_localDDC_normalPower P.isOpen_U P.invariant
    (P.continuousOn_logVolumeRemainder hh hp)
    (fun _ hz ↦ ((P.contDiffAt_logVolumeRemainder_comp hh hp hz).of_le (by simp)).contDiffWithinAt)
    hφ hc hs a b
  have h (z : V) : φ (q z) * F z ![P.B.normalAdjugate z a,P.B.normalAdjugate z b] =
      -(φ (q z) * localDDC (P.logVolumeRemainder ∘ q) z
        ![P.B.normalAdjugate z a,P.B.normalAdjugate z b]) := by
    by_cases hz : z ∈ P.U
    · have eg : P.logVolumeRemainder ∘ q =ᶠ[𝓝 z]
          fun y ↦ -Real.log ((r : ℝ) ^ 2) + Real.log (C.reducedMatrix y).det.re := by
        filter_upwards [P.isOpen_U.eventually_mem hz] with y hy
        rw [Function.comp_apply, P.logVolumeRemainder_normalPower hh hp hy, sub_eq_add_neg, add_comm]
      have el : localDDC (P.logVolumeRemainder ∘ q) z =
          localDDC (fun y ↦ Real.log (C.reducedMatrix y).det.re) z :=
        (localDDC_congr eg).trans (localDDC_const_add _ _ _)
      rw [← hF z hz, reducedRicci, ContinuousAlternatingMap.neg_apply, mul_neg]
      exact congrArg (fun T : V [⋀^Fin 2]→L[ℝ] ℝ ↦
        -(φ (q z) * T ![P.B.normalAdjugate z a,P.B.normalAdjugate z b])) el.symm
    · have hq : q z ∉ tsupport φ := fun hq ↦ hz (by
        rw [← P.B.preimage_image_normalPower P.invariant]
        exact hs hq)
      simp [image_eq_zero_of_notMem_tsupport hq]
  have hi := P.B.integrable_log_normSq_fst_mul_localDDC hφ hc a b
  change Integrable (fun y : V ↦ P.logVolumeRemainder y * localDDC φ y ![a,b]) at hl
  change (r : ℝ) * (∫ y : V, P.logVolumeRemainder y * localDDC φ y ![a,b]) =
    ∫ z : V, φ (q z) * localDDC (P.logVolumeRemainder ∘ q) z
      ![P.B.normalAdjugate z a,P.B.normalAdjugate z b] at he
  have hd (y : V) : -P.logVolume y * localDDC φ y ![a,b] =
      (1 - 1 / (r : ℝ)) * (Real.log (normSq (P.B.e y).1) * localDDC φ y ![a,b]) -
        P.logVolumeRemainder y * localDDC φ y ![a,b] := by
    rw [logVolume, neg_sub, sub_mul, mul_assoc]
  simp only [h, hd, integral_neg]
  refine ⟨(hi.const_mul _).sub hl, hr.neg, ?_⟩
  rw [integral_sub (hi.const_mul (1 - 1 / (r : ℝ))) hl, integral_const_mul,
    P.B.integral_log_normSq_fst_mul_localDDC hφ hc]
  erw [← he, mul_neg,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  ring

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart

namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Set Filter Complex MulAction MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1 + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1 + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1 + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] (hw : IsPositiveForm w)
    (u : C^∞⟮𝓘(ℝ, Fin (m + 1 + 1) → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart (m + 1 + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (I • hw.chartGradient u q (q.val b)) 0)
variable [T3Space X] {f : C^∞⟮𝓘(ℝ, Fin (m + 1 + 1) → ℂ), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hhol : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1 + 1) → ℂ) 𝓘(ℂ, Fin (m + 1 + 1) → ℂ) ω
      (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0)
    (hp : ∀ (g : Circle) (q : Chart (m + 1 + 1) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

local notation "V" => (Fin (m + 1) → ℂ)
local notation "dV" => (MeasureTheory.volume : Measure V)

include hs hm in
/-- On a regular level, choose a single family through any orbit.
Every power chart in the chosen slice realizes the volume law and the
weak identity with the level derivative and the global correction.
At unit scale the coefficients are those of Sun–Zhang (3.4). -/
theorem exists_circleQuotientChart_branchRicci [FaithfulSMul Circle X] [PreconnectedSpace X]
    (t : ℝ) (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ) u t)
    (x : hw.circleLevel u hgen t) :
    ∃ C : hw.CircleQuotientChart u hgen t x,
      (∀ z ∈ C.U, HasDerivAt (fun s ↦ C.reducedForm s z)
        ((2 : ℝ) • localDDC (fun b : V ↦ C.y (t,b)) z) t) ∧
      ∀ (D : Submodule ℂ V) (P : C.BranchPowerChart D),
        let r := Nat.card (linearFixingSubgroup C.ρ D)
        let q := P.B.normalPower
        let ψ := hw.circleRicciCorrection u hgen f hhol hf hp t hreg
        let F := fun z : V ↦ a • C.reducedForm t z -
          (a * t) • deriv (fun s ↦ C.reducedForm s z) t + localDDC (n := m + 1) (ψ ∘ C.proj) z
        (((dV).restrict P.U).withDensity
          (fun z ↦ ENNReal.ofReal (C.reducedMatrix z).det.re)).map q =
            (r : ℝ≥0∞) • ((dV).restrict (q '' P.U)).withDensity
              (fun y ↦ ENNReal.ofReal (Real.exp (P.logVolume y))) ∧
        LocallyIntegrableOn (fun y ↦ Real.exp (P.logVolume y)) (q '' P.U) ∧
        LocallyIntegrableOn P.logVolume (q '' P.U) ∧
        ∀ {φ : V → ℝ}, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ q '' P.U →
          ∀ v b : V,
            Integrable (fun y ↦ -P.logVolume y * localDDC φ y ![v,b]) ∧
            Integrable (fun z ↦ φ (q z) * F z ![P.B.normalAdjugate z v,P.B.normalAdjugate z b]) ∧
            (∫ y, -P.logVolume y * localDDC φ y ![v,b]) =
              2 * Real.pi * (1 - 1 / (r : ℝ)) * P.B.hyperplaneIntegral φ v b +
                (r : ℝ)⁻¹ * ∫ z, φ (q z) * F z
                  ![P.B.normalAdjugate z v,P.B.normalAdjugate z b] := by
  obtain ⟨C, h⟩ := hw.exists_circleQuotientChart_reducedRicci u hgen hs hhol hf hm t hreg x
  refine ⟨C, fun z hz ↦ (h z hz).1, ?_⟩
  intro D P r q ψ F
  have hψ : ψ ∘ C.proj = C.ricciCorrection f :=
    funext (C.circleRicciCorrection_proj f hhol hf hp hreg)
  have he (z : V) (hz : z ∈ P.U) : C.reducedRicci z = F z := by
    unfold F
    rw [hψ]
    exact (h z (P.subset hz)).2
  exact ⟨P.map_normalPower_withDensity_det_reducedMatrix hhol hp,
    P.locallyIntegrableOn_exp_logVolume hhol hp, P.locallyIntegrableOn_logVolume hhol hp,
    fun {_} hφ hc hu ↦ P.integral_neg_logVolume_mul_localDDC_of_eq hhol hp he hφ hc hu⟩

end LeanGeometry.Kahler.IsPositiveForm
