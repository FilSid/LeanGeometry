module

public import LeanGeometry.Bridges.Kahler.ShrinkerScalarDrift
import LeanGeometry.Bridges.Kahler.ShrinkerDriftNonneg
import LeanGeometry.Bridges.Kahler.RealModel
import LeanGeometry.Bridges.Kahler.ShrinkerRealDrift
import LeanGeometry.Bridges.Kahler.ShrinkerRealSoliton
import LeanGeometry.Bridges.Kahler.ShrinkerCountable
import Mathlib.Tactic.Linarith

/-! # Nonnegative scalar curvature of a complete Kähler shrinker

The drift equation holds before any Ricci sign is available. On the negative
set it gives a quadratic inequality with the complex dimension as coefficient.
The real shrinker equation supplies the weighted distance comparison.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "E" => EuclideanSpace ℂ (Fin n)

/-- Nonnegativity of the real scalar curvature at arbitrary shrinking scale. -/
theorem realScalar_nonneg (hs : IsKahlerRicciShrinker w f a) (o : X) :
    0 ≤ hs.positive.realScalar o := by
  by_cases hzero : n = 0
  · have h := hs.driftLaplacian_realScalar_le o
    rw [show (n : ℝ) = 0 by exact_mod_cast hzero, zero_mul, mul_zero, zero_mul] at h
    exact le_of_not_gt fun hn ↦ (sq_pos_of_ne_zero hn.ne).not_ge (by linarith only [h])
  let : ConnectedSpace X := ⟨⟨o⟩⟩
  let : NeZero n := ⟨hzero⟩
  let : NeZero (Module.finrank ℝ E) := realEuclideanModel_finrank_ne_zero n
  let := hs.complete.sigmaCompactSpace
  obtain ⟨g, hg, hc⟩ := hs.complete
  refine Riemannian.nonneg_of_drift_le_neg_sq g (smoothRealModelEquiv f) ⟨hc⟩ ?_
    (smoothRealModelEquiv hs.positive.realScalar).contMDiff (Nat.cast_nonneg n) ?_ o
  · intro x v
    exact (mul_nonneg hs.scale_pos.le (metric_inner_self_nonneg g x v)).trans
      (hs.real_equation hg x v v).ge
  · intro x hn
    have h := hs.driftLaplacian_realScalar_le x
    have hn' : hs.positive.realScalar x < 0 := hn
    have hsign := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n)) hs.scale_pos.le) hn'.le
    have hb : hs.positive.realScalar x ^ 2 ≤
        (n : ℝ) * -hs.positive.driftLaplacian f hs.positive.realScalar x := by
      linarith only [h, hsign]
    rw [hs.positive.driftLaplacian_eq_laplacian_sub_inner f _ hg] at hb
    exact hb

/-- Nonnegativity in the Hermitian trace convention, with no Ricci sign hypothesis. -/
theorem scalar_nonneg (hs : IsKahlerRicciShrinker w f a) (x : X) :
    0 ≤ hs.positive.scalar x := by
  have h := hs.realScalar_nonneg x
  rw [IsPositiveForm.realScalar_apply] at h
  exact nonneg_of_mul_nonneg_right h zero_lt_two

end LeanGeometry.Kahler.IsKahlerRicciShrinker
