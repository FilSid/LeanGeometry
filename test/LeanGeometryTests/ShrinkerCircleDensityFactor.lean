module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleDensityFactor
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open Filter Set
open scoped Topology

assert_no_sorry exists_continuousOn_factor_of_isOpenMap

namespace Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

assert_no_sorry exists_continuousOn_factor_proj

example {U : Set E} {f g : Q → ℝ} {h : E → ℂ}
    (hU : IsOpen U) (hu : U ⊆ C.U) (hc : ContinuousOn h U) (hn : ∀ z ∈ U, h z ≠ 0)
    (hm : ∀ z ∈ U, g (C.proj z) = Complex.normSq (h z) * f (C.proj z))
    (hd : U ⊆ closure {z | f (C.proj z) ≠ 0}) :
    ∃ K : Q → ℝ, ContinuousOn K (C.proj '' U) ∧
      (∀ z ∈ U, K (C.proj z) = Complex.normSq (h z)) ∧
      ∀ q ∈ C.proj '' U, 0 < K q ∧ g q = K q * f q := by
  obtain ⟨K, hK, he⟩ := C.exists_continuousOn_factor_proj hU hu
    (Complex.continuous_normSq.comp_continuousOn hc) hm hd
  refine ⟨K, hK, he, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [he z hz]
  exact ⟨lt_of_le_of_ne (Complex.normSq_nonneg _)
    (Ne.symm (Complex.normSq_eq_zero.not.mpr (hn z hz))), hm z hz⟩

end Kahler.IsPositiveForm.CircleQuotientChart
end LeanGeometry
