module

import LeanGeometry.Geometry.Complex.ContractingSection
import Mathlib.Util.AssertNoSorry

/-! The section parametrizes the entire backward limit fiber, in every dimension. -/

open KAWA Filter Set
open scoped Topology ContDiff

variable {X : Type*} [TopologicalSpace X]

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ : Flow ℝ X) (Z : X → E) (A : Set X) (x : X)
    (hlim : ∀ y ∈ A, Tendsto (fun t ↦ Ψ t y) atBot (𝓝 x))
    (hA : ∀ t, MapsTo (Ψ t) A A) (hZ : ∀ t y, Z (Ψ t y) = Real.exp t • Z y)
    (L : E → X) (hr : ∀ᶠ z in 𝓝 0, Z (L z) = z ∧ L z ∈ A)
    (hl : ∀ᶠ y in 𝓝 x, y ∈ A → L (Z y) = y) : BijOn Z A univ :=
  bijOn_of_contracting_flow Ψ Z A x hlim hA hZ L hr hl

assert_no_sorry KAWA.bijOn_of_contracting_flow

variable {n d : ℕ} [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin d → ℂ)

example (Ψ : Flow ℝ X) (Z : X → V) (R : X → X) (x : X)
    (hΨ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Ψ t (e.val.symm z) ∈ q.val.source → ContDiffAt ℂ 2 (q.val ∘ Ψ t ∘ e.val.symm) z)
    (hlim : ∀ y, Tendsto (fun t ↦ Ψ t y) atBot (𝓝 (R y)))
    (hR : ∀ t y, R (Ψ t y) = R y) (hZ : ∀ t y, Z (Ψ t y) = Real.exp t • Z y)
    (hloc : ∃ (U : Set X) (L : V → X), IsOpen U ∧ x ∈ U ∧ L 0 = x ∧ ContinuousAt L 0 ∧
      (∀ e : Chart n X, x ∈ e.val.source → ContDiffAt ℂ ω (e.val ∘ L) 0) ∧
      (∀ᶠ z in 𝓝 0, Z (L z) = z ∧ R (L z) = x) ∧ ∀ y ∈ U, R y = x → L (Z y) = y) :
    ∃ S : V → X, Continuous S ∧ (∀ z, Z (S z) = z) ∧ (∀ y, R y = x ↔ S (Z y) = y) ∧
      (∀ (e : Chart n X) z, S z ∈ e.val.source → ContDiffAt ℂ ω (e.val ∘ S) z) ∧
      ∀ t z, Ψ t (S z) = S (Real.exp t • z) :=
  exists_holomorphic_section_of_contracting_flow Ψ Z R x
    (fun t e q z hz hq ↦ (hΨ t e q z hz hq).differentiableAt (by simp)) hlim hR hZ hloc

assert_no_sorry KAWA.exists_holomorphic_section_of_contracting_flow
