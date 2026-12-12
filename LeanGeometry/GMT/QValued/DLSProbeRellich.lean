module

public import TauCeti.Analysis.Sobolev.RellichKondrachov
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Compact sets of scalar values with bounded zero-trace Sobolev norm

For DLS, *Q-valued functions revisited*, §2.3, Theorem 0.8. Rellich gives
compactness of the closure. To retain the boundary condition at the limit
we also prove that the image of the closed ball is already closed.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Metric Bornology Set
open scoped ENNReal

private theorem closed_hilbert_ball_image {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (L : H →L[ℝ] F) (R : ℝ) : IsClosed (L '' closedBall 0 R) := by
  let J := InnerProductSpace.toDual ℝ H
  let K := InnerProductSpace.toDual ℝ F
  let P (φ : WeakDual ℝ H) : WeakDual ℝ F :=
    StrongDual.toWeakDual (φ.toStrongDual.comp (ContinuousLinearMap.adjoint L))
  have hP : Continuous P := WeakDual.continuous_of_continuous_eval fun y =>
    WeakDual.eval_continuous (ContinuousLinearMap.adjoint L y)
  have hK : Continuous (fun y => (K y).toWeakDual) :=
    NormedSpace.Dual.toWeakDual_continuous.comp K.continuous
  have he (x : H) : P (J x).toWeakDual = (K (L x)).toWeakDual := by
    apply WeakDual.toStrongDual.injective
    ext y
    exact L.adjoint_inner_right x y
  let C := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) R
  have hC : IsCompact C := WeakDual.isCompact_closedBall _ _
  have hid : L '' closedBall 0 R = (fun y => (K y).toWeakDual) ⁻¹' (P '' C) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(J x).toWeakDual, ?_, he x⟩
      change J x ∈ closedBall 0 R
      simpa only [mem_closedBall_zero_iff, J.norm_map] using hx
    · rintro ⟨φ, hφ, hy⟩
      obtain ⟨x, hx⟩ := J.surjective φ.toStrongDual
      have hφx : (J x).toWeakDual = φ := by rw [hx]; rfl
      refine ⟨x, ?_, K.injective (StrongDual.toWeakDual.injective ?_)⟩
      · change φ.toStrongDual ∈ closedBall 0 R at hφ
        rw [← hx, mem_closedBall_zero_iff, J.norm_map] at hφ
        exact mem_closedBall_zero_iff.mpr hφ
      · rw [← he, hφx]
        exact hy
  rw [hid]
  exact (hC.image hP).isClosed.preimage hK

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- On a bounded open set, Sobolev values with a fixed zero-trace norm
bound form a compact subset of L². No boundary regularity is needed. -/
theorem dls_zero_trace_ball_compact {H : Type*} [MeasurableSpace H]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [BorelSpace H] {Ω : Opens H} (hΩ : IsBounded (Ω : Set H)) (R : ℝ) :
    IsCompact (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) '' closedBall 0 R) := by
  let L := W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
  have hL : IsCompactOperator L.toLinearMap :=
    W1p0.isCompactOperator_valueL (by norm_num) hΩ
  have hclosed := closed_hilbert_ball_image L R
  rw [← hclosed.closure_eq]
  exact hL.isCompact_closure_image_closedBall R

end LeanGeometry.QValued
