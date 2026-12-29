module

public import LeanGeometry.Geometry.Kahler.HorizontalBackwardTransition
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Evaluation on two horizontal fibers

Equal traces give equal dimensions for the ranges of idempotent matrices.
Preserving all pairings therefore suffices for a map between these fibers
to be a bijection. Linearity need not be assumed when parallel extensions
are chosen separately for each initial vector.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem trace_projection {P : M} (hp : P ^ 2 = P) :
    P.trace = (Module.finrank ℂ (LinearMap.range P.mulVecLin) : ℂ) := by
  have h : LinearMap.IsProj (LinearMap.range P.mulVecLin) P.mulVecLin := by
    refine ⟨fun u ↦ ⟨u,rfl⟩, ?_⟩
    rintro _ ⟨u,rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← sq, hp]
  rw [← h.trace, ← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]

/-- Positive definiteness in Euclidean chart coordinates. -/
theorem IsPositiveForm.eq_zero_of_chartRealMetric_self_eq_zero (hw : IsPositiveForm w)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) {u : E}
    (hu : chartRealMetric w e y u u = 0) : u = 0 := by
  by_contra hn
  have h : S u ≠ 0 := fun he ↦ hn ((S).injective (he.trans (map_zero _).symm))
  rw [chartRealMetric, realMetricPairing_apply] at hu
  exact (hw e (S y) hy _ h).ne' hu

/-- Any pairing-preserving assignment between equal-rank projected
fibers is induced by a real-linear equivalence. -/
theorem IsPositiveForm.exists_equiv_of_projection_pairing (hw : IsPositiveForm w)
    (e q : Chart n X) {x y : E} (hx : S x ∈ e.val.target) (hy : S y ∈ q.val.target)
    (P Q : M) (hp : P ^ 2 = P) (hq : Q ^ 2 = Q) (ht : P.trace = Q.trace)
    (L : LinearMap.range P.mulVecLin → E) (hL : ∀ v, Q *ᵥ S (L v) = S (L v))
    (hm : ∀ v u, chartRealMetric w q y (L v) (L u) =
      chartRealMetric w e x (T v.val) (T u.val)) :
    ∃ A : LinearMap.range P.mulVecLin ≃ₗ[ℝ] LinearMap.range Q.mulVecLin,
      ∀ v, T (A v).val = L v := by
  let g := chartRealMetric w q y
  have hsum (u v : LinearMap.range P.mulVecLin) : L (u + v) = L u + L v := by
    let a := L (u + v) - (L u + L v)
    have h (p : LinearMap.range P.mulVecLin) : g a (L p) = 0 := by
      change g (L (u + v) - (L u + L v)) _ = _
      rw [map_sub, map_add, _root_.sub_apply, _root_.add_apply,
        show g _ _ = _ from hm (u + v) p, show g _ _ = _ from hm u p, show g _ _ = _ from hm v p,
        Submodule.coe_add, map_add, map_add, _root_.add_apply, sub_self]
    apply sub_eq_zero.mp
    apply hw.eq_zero_of_chartRealMetric_self_eq_zero q hy
    change g a (L (u + v) - (L u + L v)) = 0
    rw [map_sub, map_add, h, h, h, zero_add, sub_zero]
  have hmul (r : ℝ) (u : LinearMap.range P.mulVecLin) : L (r • u) = r • L u := by
    let a := L (r • u) - r • L u
    have h (p : LinearMap.range P.mulVecLin) : g a (L p) = 0 := by
      change g (L (r • u) - r • L u) _ = _
      rw [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply,
        show g _ _ = _ from hm (r • u) p, show g _ _ = _ from hm u p,
        Submodule.coe_smul_of_tower, map_smul, map_smul, _root_.smul_apply, sub_self]
    apply sub_eq_zero.mp
    apply hw.eq_zero_of_chartRealMetric_self_eq_zero q hy
    change g a (L (r • u) - r • L u) = 0
    rw [map_sub, map_smul, h, h, smul_zero, sub_zero]
  let A : LinearMap.range P.mulVecLin →ₗ[ℝ] LinearMap.range Q.mulVecLin := {
    toFun := fun u ↦ ⟨S (L u), S (L u), hL u⟩
    map_add' := fun u v ↦ Subtype.ext (by
      change S (L (u + v)) = S (L u) + S (L v)
      rw [hsum, map_add])
    map_smul' := fun r u ↦ Subtype.ext (by
      change S (L (r • u)) = r • S (L u)
      rw [hmul, map_smul]) }
  have he (u) : T (A u).val = L u := (T).apply_symm_apply _
  have hi : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).mpr fun u hu ↦ ?_
    have hh := hm u u
    rw [← he, hu, Submodule.coe_zero, map_zero, map_zero] at hh
    have ht := hw.eq_zero_of_chartRealMetric_self_eq_zero e hx hh.symm
    exact Subtype.ext ((T).injective (ht.trans (map_zero _).symm))
  have hn : Module.finrank ℝ (LinearMap.range P.mulVecLin) =
      Module.finrank ℝ (LinearMap.range Q.mulVecLin) := by
    rw [trace_projection hp, trace_projection hq, Nat.cast_inj] at ht
    rw [finrank_real_of_complex, finrank_real_of_complex, ht]
  exact ⟨LinearEquiv.ofBijective A
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hn).mp hi⟩, he⟩

end LeanGeometry.Kahler
