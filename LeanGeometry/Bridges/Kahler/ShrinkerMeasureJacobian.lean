module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-! # The Haar coefficient of an arbitrary complex product splitting -/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Set
open scoped ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n d r : ℕ}

/-- Coordinate splitting with the specified ordering of horizontal and vertical indices. -/
@[expose] noncomputable def orderedSplit (σ : Fin n ≃ Fin d ⊕ Fin r) :
    V(n) ≃L[ℂ] (V(d) × V(r)) :=
  ((LinearEquiv.piCongrLeft' ℂ (fun _ : Fin n ↦ ℂ) σ).trans
    (LinearEquiv.sumPiEquivProdPi ℂ (Fin d) (Fin r) (fun _ ↦ ℂ))).toContinuousLinearEquiv

/-- The vertical coordinate columns of the ordered splitting give exactly
the vertical coordinate vectors, with zero horizontal component. -/
theorem orderedSplit_single_inr (σ : Fin n ≃ Fin d ⊕ Fin r) (j : Fin r) :
    orderedSplit σ (Pi.single (σ.symm (.inr j)) 1) = (0, Pi.single j 1) := by
  ext i
  · change (Pi.single (σ.symm (.inr j)) 1 : V(n)) (σ.symm (.inl i)) = 0
    simp
  · change (Pi.single (σ.symm (.inr j)) 1 : V(n)) (σ.symm (.inr i)) = (Pi.single j 1 : V(r)) i
    simp [Pi.single_apply]

/-- The ordered splitting preserves the normalized Euclidean volumes. -/
theorem euclideanSplit_orderedSplit_measurePreserving (σ : Fin n ≃ Fin d ⊕ Fin r) :
    MeasurePreserving (euclideanSplit (orderedSplit σ)) volume
      ((volume : Measure E(d)).prod (volume : Measure E(r))) := by
  let L := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ σ).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ ↦ ℂ))
  exact (WithLp.volume_preserving_ofLp E(d) E(r)).comp L.measurePreserving

/-- In adapted holomorphic coordinates the fixed product splitting contributes
the squared modulus of the determinant of its inverse in the given ordering. -/
theorem euclideanSplit_map_volume_eq (σ : Fin n ≃ Fin d ⊕ Fin r)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) :
    let k := Complex.normSq (LinearMap.det
      ((orderedSplit σ).trans P.symm).toLinearEquiv.toLinearMap)
    0 < k ∧ (volume : Measure E(n)).map (euclideanSplit P) =
      ENNReal.ofReal k • ((volume : Measure E(d)).prod (volume : Measure E(r))) := by
  intro k
  let L := euclideanSplit P
  let L₀ := euclideanSplit (orderedSplit σ)
  let A := (orderedSplit σ).trans P.symm
  let B := L₀.trans L.symm
  have hdet : LinearMap.det B.toLinearEquiv.toLinearMap = k := by
    have h := LinearMap.det_conj (A.toLinearEquiv.toLinearMap.restrictScalars ℝ)
      (euclideanModelEquiv n).toLinearEquiv
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply] at h
    exact h
  have hk : 0 < k := by
    exact Complex.normSq_pos.mpr A.toLinearEquiv.isUnit_det'.ne_zero
  refine ⟨hk, ?_⟩
  rw [← (euclideanSplit_orderedSplit_measurePreserving σ).map_eq]
  ext1 U hU
  have hU' : L ⁻¹' U = B.toLinearEquiv.toLinearMap '' (L₀ ⁻¹' U) := by
    ext x
    constructor
    · intro hx
      refine ⟨L₀.symm (L x), ?_, ?_⟩
      · simpa only [mem_preimage, L₀.apply_symm_apply] using (show L x ∈ U from hx)
      · change L.symm (L₀ (L₀.symm (L x))) = x
        rw [L₀.apply_symm_apply, L.symm_apply_apply]
    · rintro ⟨y,hy,rfl⟩
      change L (L.symm (L₀ y)) ∈ U
      rw [L.apply_symm_apply]
      exact hy
  rw [Measure.map_apply L.continuous.measurable hU, smul_apply,
    Measure.map_apply L₀.continuous.measurable hU, hU',
    Measure.addHaar_image_linearMap, hdet, abs_of_pos hk, smul_eq_mul]

end LeanGeometry.Kahler
