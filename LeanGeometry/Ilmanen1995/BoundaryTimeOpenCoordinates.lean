module

public import LeanGeometry.Ilmanen1995.PhysicalGraphInwardProduct
public import Mathlib.Topology.UnitInterval

/-! # Open time coordinates on a boundary product -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology
open scoped unitInterval

/-- The actual boundary chart and collar time together give open product
coordinates relative to nonnegative height, including the zero section.
The unit interval's upper endpoint is excluded from the coordinate domain. -/
public theorem isOpenEmbedding_boundary_time_coordinates
    {B : Type*} [TopologicalSpace B] {U : Set B} {k : U → ℝ}
    (hU : IsOpen U) (hk : IsOpenEmbedding k) :
    IsOpen {q : B × I | q.1 ∈ U ∧ q.2 < 1} ∧
      IsOpenEmbedding (fun z : {q : B × I | q.1 ∈ U ∧ q.2 < 1} ↦
        (⟨(k ⟨z.val.1,z.property.1⟩,z.val.2.val),z.val.2.property.1⟩ :
          {q : ℝ × ℝ | 0 ≤ q.2})) := by
  let J := Iio (1 : I)
  let Q := Ici (0 : ℝ)
  let R : Set Q := {q | q.val < 1}
  let T : ↥J ≃ₜ R :=
    { toFun := fun z ↦ ⟨⟨z.val.val,z.val.property.1⟩,z.property⟩
      invFun := fun z ↦ ⟨⟨z.val.val,z.val.property,z.property.le⟩,z.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val
        : Continuous (fun z : J ↦ z.val.val)).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val
        : Continuous (fun z : R ↦ z.val.val)).subtype_mk _).subtype_mk _ }
  have hRO : IsOpen R := isOpen_lt continuous_subtype_val continuous_const
  have hT : IsOpenEmbedding (fun z : J ↦ (⟨z.val.val,z.val.property.1⟩ : Q)) :=
    hRO.isOpenEmbedding_subtypeVal.comp T.isOpenEmbedding
  let D : Set (B × I) := {q | q.1 ∈ U ∧ q.2 < 1}
  have hD : IsOpen D := hU.prod isOpen_Iio
  let e : ↥D ≃ₜ U × J :=
    { toFun := fun z ↦ (⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩)
      invFun := fun z ↦ ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _
        ).prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  let e' : (ℝ × Q) ≃ₜ {q : ℝ × ℝ | 0 ≤ q.2} :=
    { toFun := fun z ↦ ⟨(z.1,z.2.val),z.2.property⟩
      invFun := fun z ↦ (z.val.1,⟨z.val.2,z.property⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
        ).subtype_mk _
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  exact ⟨hD,e'.isOpenEmbedding.comp ((hk.prodMap hT).comp e.isOpenEmbedding)⟩

end LeanGeometry.Ilmanen1995
