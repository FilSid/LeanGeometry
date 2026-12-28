module

public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

/-! # Multiplicative density along a real flow

A continuous infinitesimal rate determines a single positive cocycle.
The representation applies to solutions with arbitrary initial value.
-/

public section
namespace LeanGeometry.Kahler

open Function Set Real
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- The normalized scalar transport factor, including the formula for
all solutions of the scalar equation on each orbit. -/
theorem exists_flow_density (Φ : Flow ℝ X) {q : X → ℝ} (hq : Continuous q) :
    ∃ ρ : ℝ → X → ℝ, Continuous (uncurry ρ) ∧
      (∀ t x, ρ t x = exp (∫ s in 0..t, q (Φ s x))) ∧
      (∀ t x, 0 < ρ t x) ∧ (∀ x, ρ 0 x = 1) ∧
      (∀ t s x, ρ (t + s) x = ρ t (Φ s x) * ρ s x) ∧
      (∀ t x, HasDerivAt (fun s ↦ ρ s x) (q (Φ t x) * ρ t x) t) ∧
      ∀ (x : X) (u : ℝ → ℝ), (∀ t, HasDerivAt u (q (Φ t x) * u t) t) →
        ∀ t, u t = ρ t x * u 0 := by
  let Q (x : X) (t : ℝ) := q (Φ t x)
  let ρ := fun (t : ℝ) (x : X) ↦ exp (∫ s in 0..t, Q x s)
  have h₀ (x : X) : ρ 0 x = 1 := by simp [ρ]
  have hp (t : ℝ) (x : X) : 0 < ρ t x := exp_pos _
  have hd (t : ℝ) (x : X) : HasDerivAt (fun s ↦ ρ s x) (q (Φ t x) * ρ t x) t := by
    have h : Continuous (Q x) := hq.comp (Φ.continuous continuous_id continuous_const)
    have he := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
      (h.stronglyMeasurableAtFilter _ _) h.continuousAt
    simpa only [ρ,Q,mul_comm] using he.exp
  have hu (x : X) (u : ℝ → ℝ) (h : ∀ t, HasDerivAt u (q (Φ t x) * u t) t)
      (t : ℝ) : u t = ρ t x * u 0 := by
    have hz (s : ℝ) : HasDerivAt (fun r ↦ u r / ρ r x) 0 s := by
      convert (h s).div (hd s x) (hp s x).ne' using 1
      ring
    have he := is_const_of_deriv_eq_zero (fun s ↦ (hz s).differentiableAt)
      (fun s ↦ (hz s).deriv) t 0
    rw [h₀,div_one] at he
    exact (div_eq_iff (hp t x).ne').mp he |>.trans (mul_comm _ _)
  refine ⟨ρ,?_,fun _ _ ↦ rfl,hp,h₀,?_,hd,hu⟩
  · have hc : Continuous (uncurry Q) :=
      hq.comp (Φ.continuous continuous_snd continuous_fst)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := MeasureTheory.volume) (a₀ := 0) (f := fun p : ℝ × X ↦ Q p.2)
      (hc.comp (continuous_fst.snd.prodMk continuous_snd)) continuous_fst).rexp
  intro t s x
  have h (r : ℝ) : HasDerivAt (fun u ↦ ρ (u + s) x) (q (Φ r (Φ s x)) * ρ (r + s) x) r := by
    have h₁ := (hd (r + s) x).comp (h := fun v ↦ v + s) r ((hasDerivAt_id' r).add_const s)
    simpa only [comp_def,Φ.map_add,mul_one] using h₁
  simpa only [zero_add] using hu (Φ s x) (fun u ↦ ρ (u + s) x) h t

end LeanGeometry.Kahler
