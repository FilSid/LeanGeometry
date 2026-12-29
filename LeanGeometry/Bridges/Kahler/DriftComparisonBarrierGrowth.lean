module

public import LeanGeometry.Bridges.Kahler.DriftComparisonBarrierShrinker
import LeanGeometry.Bridges.Kahler.DriftComparisonBarrierChain
import LeanGeometry.Bridges.Kahler.DriftEigenfunction
import LeanGeometry.Bridges.Kahler.DriftBochnerBarrier
import LeanGeometry.Geometry.Kahler.DriftBochner
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # Polynomial gradient growth of a homogeneous drift eigenfunction -/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

omit [T3Space X] [SigmaCompactSpace X] in
private theorem driftLaplacian_one (hw : IsPositiveForm w) (f : FunR) (x : X) :
    hw.driftLaplacian f (1 : FunR) x = 0 := by
  have hconst : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    funext y
    exact deriv_const y 1
  simpa only [hconst, deriv_const, zero_mul, add_zero] using
    hw.driftLaplacian_comp f f (1 : FunR) (g := fun _ ↦ 1) contDiff_const rfl x

/-- A drift eigenfunction of rate below the shrinking rate has zero gradient
when its weighted Dirichlet energy is finite. -/
theorem IsKahlerRicciShrinker.gradientSq_eq_zero_of_drift_eigenfunction_rate_lt
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a) (F u : FunR)
    {A rate : ℝ} (hA : 0 ≤ A) (hrate : rate < a)
    (hF : ∀ t, IsCompact {x | F x ≤ t})
    (hFG : ∀ x, hs.positive.gradientSq F x ≤ A * (1 + F x))
    (hu : ∀ x, hs.positive.driftLaplacian f u x = -rate * u x)
    (hi : Integrable (hs.positive.gradientSq u) (hs.positive.weightedVolume f))
    (x : X) : hs.positive.gradientSq u x = 0 := by
  let hw := hs.positive
  let U : FunR := ⟨hw.gradientSq u, hw.gradientSq_contMDiff u⟩
  have hP (y : X) : 0 < (1 : FunR) y := zero_lt_one
  have hU (y : X) : U y = (1 : FunR) y ^ 2 * U y := by
    change U y = (1 : ℝ) ^ 2 * U y
    rw [one_pow, one_mul]
  have hb : ∀ y, 4 * (a - rate) * U y ^ 2 + hw.gradientSq U y ≤
      2 * U y * hw.driftLaplacian f U y :=
    hs.driftLaplacian_gradientSq_ge u U (fun _ ↦ rfl) hu
  have hL (y : X) (_ : (0 : ℝ) < U y) :
      hw.driftLaplacian f (1 : FunR) y ≤ (a - rate) * (1 : FunR) y := by
    rw [driftLaplacian_one]
    change 0 ≤ (a - rate) * 1
    exact mul_nonneg (sub_nonneg.mpr hrate.le) zero_le_one
  by_contra hx
  have hpos : 0 < U x := (hw.gradientSq_nonneg u x).lt_of_ne (Ne.symm hx)
  have hz := (hw.drift_and_gradientSq_eq_zero_of_comparison_barrier f F 1 U U hA hF hFG
    le_rfl hP (hw.gradientSq_nonneg u) hU hb hL hi x hpos).1
  have h := hw.drift_inequality_of_sq_mul f 1 U U hP hU hb x
  rw [hz, mul_zero, driftLaplacian_one, sub_zero] at h
  change (1 : ℝ) ^ 2 * hw.gradientSq U x + 4 * 1 * U x ^ 2 * ((a - rate) * 1) ≤ 0 at h
  have hstrict : 0 < 4 * 1 * U x ^ 2 * ((a - rate) * 1) := by
    have hk := sub_pos.mpr hrate
    positivity
  exact (not_lt_of_ge h) (add_pos_of_nonneg_of_pos
    (mul_nonneg (sq_nonneg _) (hw.gradientSq_nonneg U x)) hstrict)

private theorem exists_gradientSq_le_of_exterior_barrier [PreconnectedSpace X]
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a) (F P u : FunR)
    {A rate R : ℝ} (hA : 0 ≤ A)
    (hF : ∀ t, IsCompact {x | F x ≤ t})
    (hFG : ∀ x, hs.positive.gradientSq F x ≤ A * (1 + F x))
    (hP : ∀ x, 0 < P x)
    (hu : ∀ x, hs.positive.driftLaplacian f u x = -rate * u x)
    (hi : Integrable (hs.positive.gradientSq u) (hs.positive.weightedVolume f))
    (hLP : ∀ x, R < F x → hs.positive.driftLaplacian f P x ≤ (a - rate) * P x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, hs.positive.gradientSq u x ≤ M * P x ^ 2 := by
  cases isEmpty_or_nonempty X with
  | inl hempty => exact ⟨0, le_rfl, fun x ↦ (hempty.false x).elim⟩
  | inr hnonempty =>
    obtain ⟨x₀⟩ := hnonempty
    let K := {x | F x ≤ max R (F x₀)}
    have hK : IsCompact K := hF _
    let v := fun x ↦ hs.positive.gradientSq u x / P x ^ 2
    have hpos (x : X) : 0 < P x ^ 2 := pow_pos (hP x) 2
    have hc : Continuous v := (hs.positive.gradientSq_contMDiff u).continuous.div
      (P.contMDiff.continuous.pow 2) (fun x ↦ (hpos x).ne')
    obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    let M := max 0 L
    have hm : 0 ≤ M := le_max_left _ _
    have hcore (x : X) (hx : x ∈ K) : hs.positive.gradientSq u x ≤ M * P x ^ 2 :=
      (div_le_iff₀ (hpos x)).mp ((le_abs_self (v x)).trans
        ((by simpa only [Real.norm_eq_abs] using hL x hx : |v x| ≤ L).trans (le_max_right _ _)))
    refine ⟨M, hm, hs.gradientSq_le_of_eigenfunction_barrier F P u hA hm hF hFG hP hu hi ?_
      (hcore x₀ (le_max_right R (F x₀)))⟩
    intro x hx
    apply hLP x
    exact lt_of_not_ge (fun h ↦ (not_lt_of_ge (hcore x (h.trans (le_max_left R (F x₀))))) hx)

/-- A homogeneous drift eigenfunction has the global polynomial gradient
bound with exponent rate/a−1. The proof uses an exterior scalar barrier above the shrinking rate. -/
theorem IsKahlerRicciShrinker.exists_gradientSq_le_rpow_of_eigenfunction [PreconnectedSpace X]
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a) (F u : FunR)
    {κ rate : ℝ} (hF : ∀ t, IsCompact {x | F x ≤ t}) (hF₁ : ∀ x, 1 ≤ F x)
    (hFG : ∀ x, hs.positive.gradientSq F x ≤ 2 * a * F x)
    (hLF : ∀ x, hs.positive.driftLaplacian f F x = κ - 2 * a * F x)
    (hG : ∀ x, hs.positive.gradientPair F u x = rate * u x)
    (hu : ∀ x, hs.positive.driftLaplacian f u x = -rate * u x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, hs.positive.gradientSq u x ≤ C * F x ^ (rate / a - 1) := by
  have ha : 0 < 2 * a := mul_pos zero_lt_two hs.scale_pos
  have hFG' (x : X) : hs.positive.gradientSq F x ≤ 2 * a * (1 + F x) :=
    (hFG x).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ha.le)
  obtain ⟨_, _, _, hi, _⟩ :=
    hs.positive.integrable_sq_and_gradientSq_of_drift_eigenfunction f F u hF ha hLF hG hu
  rcases lt_trichotomy rate a with hlt | heq | hgt
  · refine ⟨0, le_rfl, fun x ↦ ?_⟩
    rw [hs.gradientSq_eq_zero_of_drift_eigenfunction_rate_lt F u ha.le hlt hF hFG' hu hi, zero_mul]
  · have hLP (x : X) (_ : 0 < F x) : hs.positive.driftLaplacian f (1 : FunR) x ≤
        (a - rate) * (1 : FunR) x := by
      rw [driftLaplacian_one, heq, sub_self, zero_mul]
    obtain ⟨M, hM, hb⟩ := exists_gradientSq_le_of_exterior_barrier hs F 1 u ha.le hF hFG'
      (fun _ ↦ zero_lt_one) hu hi hLP
    refine ⟨M, hM, fun x ↦ ?_⟩
    have hx := hb x
    change hs.positive.gradientSq u x ≤ M * (1 : ℝ) ^ 2 at hx
    simpa only [heq, div_self hs.scale_pos.ne', sub_self, Real.rpow_zero, one_pow, mul_one] using hx
  · obtain ⟨P, R, B, hB, hP, hLP, hbound⟩ :=
      hs.positive.exists_driftBochnerBarrier f F hs.scale_pos hgt hF₁ hFG hLF
    obtain ⟨M, hM, hb⟩ := exists_gradientSq_le_of_exterior_barrier hs F P u
      ha.le hF hFG' hP hu hi hLP
    exact ⟨M * B, mul_nonneg hM hB, fun x ↦
      (hb x).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hbound x) hM)⟩

end LeanGeometry.Kahler
