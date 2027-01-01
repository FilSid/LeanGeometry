module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleVariationTransition
import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciRestriction
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Filter
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "V" => (Fin m → ℂ)
local notation "K" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℂ, Fin (m + 1) → ℂ)

example [T3Space X] {f : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hh : ∀ g : Circle, ContMDiff J J ω (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0) (he : C.proj 0 = D.proj 0) :
    ∃ A : V → V, A 0 = 0 ∧ IsLocalDiffeomorphAt K K ω A 0 ∧
      ∀ᶠ p in 𝓝 (0 : V), p ∈ C.U ∧ A p ∈ D.U ∧ C.proj p = D.proj (A p) ∧
        deriv (fun r ↦ C.reducedForm r p) t =
          (deriv (fun r ↦ D.reducedForm r (A p)) t).compContinuousLinearMap (fderiv ℝ A p) := by
  obtain ⟨C', hc, -, hσ, -, hω, -, -, hC⟩ := C.exists_reducedRicci_restriction hs hh hf hm univ_mem
  obtain ⟨D', hd, -, hτ, -, hη, -, -, hD⟩ := D.exists_reducedRicci_restriction hs hh hf hm univ_mem
  have hπ : C'.proj = C.proj := by unfold proj; rw [hσ]
  have hπ' : D'.proj = D.proj := by unfold proj; rw [hτ]
  obtain ⟨A, ha, hA, h⟩ := C'.exists_deriv_reducedForm_transition D' hh
    (fun p hp ↦ (hC p hp).1) (fun p hp ↦ (hD p hp).1) C'.zero_mem_U D'.zero_mem_U
    (by rw [hπ, hπ', he])
  refine ⟨A, ha, hA, ?_⟩
  filter_upwards [h] with p hp
  obtain ⟨hu, hv, heq, -, -, -, hderiv⟩ := hp
  rw [hπ, hπ'] at heq
  rw [hω, hη] at hderiv
  exact ⟨(hc hu).1, (hd hv).1, heq, hderiv⟩

assert_no_sorry exists_deriv_reducedForm_transition

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
