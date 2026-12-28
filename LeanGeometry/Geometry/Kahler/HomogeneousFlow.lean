module

public import LeanGeometry.Geometry.Kahler.AnalyticDescent
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! # Descent of flows through homogeneous coordinates

Complex infinitesimal weights give a globally defined diagonal action
in ambient coordinates. This yields holomorphic germs at all points,
including singular points of the image.
-/

public section
namespace LeanGeometry.Kahler

open Topology Function
open scoped ContDiff

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Integrate the infinitesimal weight of an observable along a real
flow. It suffices to know the time derivative at zero at each point. -/
theorem eq_cexp_mul_of_hasDerivAt (Φ : Flow ℝ X) {h : X → ℂ} {c : ℂ}
    (hd : ∀ x, HasDerivAt (fun t ↦ h (Φ t x)) (c * h x) 0) (x : X) (t : ℝ) :
    h (Φ t x) = Complex.exp (c * t) * h x := by
  have hd' (s : ℝ) : HasDerivAt (fun u ↦ h (Φ u x)) (c * h (Φ s x)) s := by
    have h₀ := hd (Φ s x)
    have h₁ := (hasDerivAt_id' s).sub_const s
    have h₂ := (show HasDerivAt (fun u ↦ h (Φ u (Φ s x))) (c * h (Φ s x)) (s - s)
      by rw [sub_self]; exact h₀).scomp (h := fun u ↦ u - s) s h₁
    simpa only [comp_def, ← Φ.map_add, sub_add_cancel, one_smul] using h₂
  have hzero (s : ℝ) : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(c * u)) * h (Φ u x)) 0 s := by
    convert ((((hasDerivAt_id' s).ofReal_comp.const_mul c).neg.cexp).mul (hd' s)) using 1
    rw [Complex.ofReal_one]
    ring
  have he := is_const_of_deriv_eq_zero (fun s ↦ (hzero s).differentiableAt)
    (fun s ↦ (hzero s).deriv) t 0
  rw [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul,
    Φ.map_zero_apply, Complex.exp_neg] at he
  exact (inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)).mp he

/-- Homogeneous separating coordinates suffice to descend the action.
No smoothness or compactness of any fiber is required. -/
theorem existsUnique_descended_flow_of_homogeneous {d : ℕ} {π : X → Y}
    (Φ : Flow ℝ X) (hπ : IsQuotientMap π) (p : Y → Fin d → ℂ)
    (hp : Injective p) (c : Fin d → ℂ)
    (hd : ∀ x i, HasDerivAt (fun t ↦ p (π (Φ t x)) i) (c i * p (π x) i) 0) :
    ∃! Ψ : Flow ℝ Y, (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      (∀ t y i, p (Ψ t y) i = Complex.exp (c i * t) * p y i) ∧
      ∀ t y, HasHolomorphicGerm p (Ψ t) y := by
  have h (t : ℝ) (x : X) (i : Fin d) :
      p (π (Φ t x)) i = Complex.exp (c i * t) * p (π x) i :=
    eq_cexp_mul_of_hasDerivAt Φ (h := fun z ↦ p (π z) i) (fun z ↦ hd z i) x t
  obtain ⟨Ψ,he,hu⟩ := existsUnique_quotient_flow Φ hπ (by
    intro t x y he
    exact hp (funext fun i ↦ by rw [h,h,he]))
  have hΨ (t : ℝ) (y : Y) (i : Fin d) :
      p (Ψ t y) i = Complex.exp (c i * t) * p y i := by
    obtain ⟨x,rfl⟩ := hπ.surjective y
    rw [← he, h]
  refine ⟨Ψ,⟨he,hΨ,?_⟩,fun Ξ hΞ ↦ hu Ξ hΞ.1⟩
  intro t y
  refine ⟨fun z i ↦ Complex.exp (c i * t) * z i, contDiffAt_pi.mpr ?_, ?_⟩
  · exact fun i ↦ contDiffAt_const.mul (contDiffAt_apply ℂ (fun _ : Fin d ↦ ℂ) i (p y))
  exact Filter.Eventually.of_forall fun z ↦ funext fun i ↦ (hΨ t z i).symm

end LeanGeometry.Kahler
