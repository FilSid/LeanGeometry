module

import LeanGeometry.Bridges.Kahler.HolomorphicLocalFlow
import LeanGeometry.Bridges.Kahler.HolomorphicComplexTime
import Mathlib.Util.AssertNoSorry

/-! Local real flows, complex-time differentials and extension through a section. -/

open KAWA Filter LeanGeometry.Kahler
open scoped ContDiff Manifold Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

example {Y : V → V} {z : V} (hY : ContDiffAt ℂ ω Y z) :
    ∃ S : ℝ → V → V, (∀ y, S 0 y = y) ∧
      ∀ᶠ p : ℝ × V in 𝓝 (0, z), DifferentiableAt ℝ (Function.uncurry S) p ∧
        DifferentiableAt ℂ (S p.1) p.2 ∧
        HasDerivAt (fun s ↦ S s p.2) (Y (S p.1 p.2)) p.1 :=
  exists_holomorphic_local_flow hY

example (R : ℝ → V → V) {Y : V → V} {z : V}
    (hY : ContDiffAt ℂ ω Y z)
    (hR : ∀ᶠ p : ℝ × V in 𝓝 (0, z), DifferentiableAt ℝ (Function.uncurry R) p ∧
      DifferentiableAt ℂ (R p.1) p.2 ∧
      HasDerivAt (fun s ↦ R s p.2) (Y (R p.1 p.2)) p.1 ∧
      fderiv ℂ (R p.1) p.2 (Y p.2) = Y (R p.1 p.2)) :
    ∃ S : ℝ → V → V, (∀ y, S 0 y = y) ∧ ContinuousAt (Function.uncurry S) (0,z) ∧
      ContDiffAt ℂ ω (fun p : ℂ × V ↦ R p.1.re (S p.1.im p.2)) (0,z) ∧
      ∀ᶠ p : ℂ × V in 𝓝 (0,z), HasDerivAt (fun s : ℂ ↦ R s.re (S s.im p.2))
        (Y (R p.1.re (S p.1.im p.2))) p.1 :=
  exists_complex_time_flow R hY hR

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
local notation "M" => 𝓘(ℂ, V)

example (Φ : Flow ℝ X) (hh : ∀ t, ContMDiff M M ω (Φ t)) (q : Chart n X)
    {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (Y : V → V)
    (hvel : ∀ x ∈ q.val.source, HasDerivAt (fun t ↦ q.val (Φ t x)) (Y (q.val x)) 0)
    (σ : E → X) (hσ : ContMDiffAt 𝓘(ℂ, E) M ω σ 0) (hx : σ 0 ∈ q.val.source) :
    ∃ F : ℂ × E → X, F 0 = σ 0 ∧ ContMDiffAt 𝓘(ℂ, ℂ × E) M ω F 0 ∧
      (∀ᶠ z in 𝓝 0, ∀ t : ℝ, F (t,z) = Φ t (σ z)) ∧
      (∀ (t : ℝ) (p : ℂ × E), F ((t : ℂ) + p.1, p.2) = Φ t (F p)) ∧
      ∀ᶠ p in 𝓝 (0 : ℂ × E), F p ∈ q.val.source ∧
        HasDerivAt (fun t : ℂ ↦ q.val (F (t,p.2))) (Y (q.val (F p))) p.1 :=
  exists_complex_time_through_section Φ hh q Y hvel σ hσ hx

assert_no_sorry LeanGeometry.Kahler.exists_holomorphic_local_flow
assert_no_sorry LeanGeometry.Kahler.exists_complex_time_flow
assert_no_sorry LeanGeometry.Kahler.exists_complex_time_through_section
