module

public import Mathlib.MeasureTheory.Integral.TorusIntegral
import TauCeti.MeasureTheory.Integral.Torus.ContinuousMap

/-! # Integrating finite sums on the distinguished boundary of a polydisc -/

public section
namespace LeanGeometry

open Metric Set TauCeti

/-- A finite sum of continuous boundary values may be integrated term by term.
The ambient function need only agree with the sum on the torus. -/
theorem torusIntegral_eq_sum_of_eqOn {H : Type*} [Fintype H] {n : ℕ}
    (c : Fin n → ℂ) (R : Fin n → ℝ) (hR : ∀ i, 0 < R i)
    (F : (Fin n → ℂ) → ℂ) (G : H → (Fin n → ℂ) → ℂ)
    (hG : ∀ g, ContinuousOn (G g) (univ.pi fun i ↦ sphere (c i) (R i)))
    (he : ∀ w ∈ univ.pi (fun i ↦ sphere (c i) (R i)), F w = ∑ g, G g w) :
    (∯ w in T(c, R), F w) = ∑ g, (∯ w in T(c, R), G g w) := by
  let B := (i : Fin n) → sphere (c i) |R i|
  let p : B → (Fin n → ℂ) := fun z i ↦ z i
  have hp : Continuous p := continuous_pi fun i ↦ (continuous_apply i).subtype_val
  have hm (z : B) : p z ∈ univ.pi (fun i ↦ sphere (c i) (R i)) := by
    intro i _
    simpa only [p, abs_of_pos (hR i)] using (z i).property
  let f : H → C(B, ℂ) := fun g ↦ ⟨G g ∘ p, (hG g).comp_continuous hp hm⟩
  have hsum : torusIntegralCLM c R (∑ g, f g) = ∯ w in T(c, R), F w := by
    apply torusIntegralCLM_eq_torusIntegral
    intro z
    rw [ContinuousMap.sum_apply]
    exact (he (p z) (hm z)).symm
  rw [← hsum, map_sum]
  exact Finset.sum_congr rfl fun g _ ↦
    torusIntegralCLM_eq_torusIntegral c R (f g) (G g) (fun _ ↦ rfl)

end LeanGeometry
