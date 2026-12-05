module

public import LeanGeometry.Ilmanen1995.CutOpenNativeInwardFrontier
public import LeanGeometry.Ilmanen1995.CutOpenCollarDiskRecognition
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The actual Jordan separation certificate for a pushed contour -/

namespace LeanGeometry.Ilmanen1995

open Bornology Set Function Topology Schoenflies
open scoped unitInterval

local notation "Plane" => Schoenflies.Plane

/-- The same plane read in the original complex chart and in the
coordinate convention of the available Jordan separation APIs. -/
@[expose] public noncomputable def complexToSchoenfliesPlane : ℂ ≃L[ℝ] Plane :=
  (Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm).trans
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).symm

/-- The literal normalized phase of an embedded circle gives a Jordan
curve, with the same range. -/
public theorem isJordanCurve_range_addCircle {T : ℝ} (hT : 0 < T)
    (γ : AddCircle T → Plane) (hγ : Continuous γ) (hγI : Injective γ) :
    IsJordanCurve (range γ) := by
  let : Fact (0 < T) := ⟨hT⟩
  let g (t : ℝ) := γ ((T*t : ℝ) : AddCircle T)
  have hCoord (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : T*t ∈ Ico (0 : ℝ) (0+T) := by
    refine ⟨mul_nonneg hT.le ht.1,?_⟩
    simpa only [zero_add,mul_one] using mul_lt_mul_of_pos_left ht.2 hT
  refine ⟨g,⟨(hγ.comp ((AddCircle.continuous_mk' T).comp
    (continuous_const.mul continuous_id))).continuousOn,?_,?_⟩,?_⟩
  · change γ ((T*0 : ℝ) : AddCircle T) = γ ((T*1 : ℝ) : AddCircle T)
    rw [mul_zero,mul_one,AddCircle.coe_zero,AddCircle.coe_period]
  · intro t ht s hs h
    exact mul_left_cancel₀ hT.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (hCoord t ht) (hCoord s hs)).mp (hγI h))
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨t,_,rfl⟩
      exact ⟨((T*t : ℝ) : AddCircle T),rfl⟩
    · rintro _ ⟨z,rfl⟩
      obtain ⟨r,hr,rfl⟩ := AddCircle.eq_coe_Ico z
      refine ⟨r/T,⟨div_nonneg hr.1 hT.le,(div_le_one₀ hT).mpr hr.2.le⟩,?_⟩
      change γ ((T * (r/T) : ℝ) : AddCircle T) = γ (r : AddCircle T)
      rw [mul_comm T,div_mul_cancel₀ _ hT.ne']

/-- When both complementary sides of the compact realization are
already identified by the geometric push, a Jordan curve equal to its
frontier is separating. Its inside is exactly the realized interior. -/
public theorem separating_frontier_of_connected_sides
    {K : Set Plane} (hK : IsCompact K) (hReg : K = closure (interior K))
    (hInt : IsConnected (interior K)) (hExt : IsConnected Kᶜ)
    (hJordan : IsJordanCurve (frontier K)) :
    IsSeparating (frontier K) ∧ inside (frontier K) = interior K ∧
      outside (frontier K) = Kᶜ := by
  let C := frontier K
  have hInFr : frontier (interior K) = C := by
    change frontier (interior K) = frontier K
    rw [hK.isClosed.frontier_eq,isOpen_interior.frontier_eq,← hReg]
  have hOutFr : frontier Kᶜ = C := frontier_compl K
  have hUnion : interior K ∪ Kᶜ = Cᶜ := by
    change _ = (frontier K)ᶜ
    rw [hK.isClosed.frontier_eq,sdiff_eq,compl_inter,compl_compl,union_comm]
  have hParts (x : Plane) : x ∉ C ↔ x ∈ interior K ∨ x ∈ Kᶜ := by
    change x ∈ Cᶜ ↔ x ∈ interior K ∪ Kᶜ
    rw [hUnion]
  have hCompIn {x : Plane} (hx : x ∈ interior K) :
      connectedComponentIn Cᶜ x = interior K :=
    Plane.connectedComponentIn_eq_of_frontier_disjoint isOpen_interior hInt.isPreconnected
      (hUnion ▸ subset_union_left) (by rw [hInFr,inter_compl_self]) hx
  have hCompOut {x : Plane} (hx : x ∈ Kᶜ) :
      connectedComponentIn Cᶜ x = Kᶜ :=
    Plane.connectedComponentIn_eq_of_frontier_disjoint hK.isClosed.isOpen_compl hExt.isPreconnected
      (hUnion ▸ subset_union_right) (by rw [hOutFr,inter_compl_self]) hx
  have hUnbounded : ¬ IsBounded Kᶜ := fun h ↦ NormedSpace.unbounded_univ ℝ Plane
    (by simpa only [union_compl_self] using hK.isBounded.union h)
  have hInside : inside C = interior K := by
    refine subset_antisymm ?_ ?_
    · rintro x ⟨hx,hb⟩
      rcases (hParts x).mp hx with hin | hout
      · exact hin
      · exact (hUnbounded (hCompOut hout ▸ hb)).elim
    · exact fun x hx ↦ ⟨(hParts x).mpr (Or.inl hx),hCompIn hx ▸ hK.isBounded.subset interior_subset⟩
  have hOutside : outside C = Kᶜ := by
    refine subset_antisymm ?_ ?_
    · rintro x ⟨hx,hb⟩
      rcases (hParts x).mp hx with hin | hout
      · exact (hb ((hCompIn hin).symm ▸ hK.isBounded.subset interior_subset)).elim
      · exact hout
    · exact fun x hx ↦ ⟨(hParts x).mpr (Or.inr hx),fun hb ↦ hUnbounded (hCompOut hx ▸ hb)⟩
  exact ⟨⟨hJordan,hInside.symm ▸ hInt,hOutside.symm ▸ hExt,hInside.symm ▸ hInFr,
    hOutside.symm ▸ hOutFr⟩,hInside,hOutside⟩

/-- Transports an actual circle on the literal complex frontier to a
certified separating Jordan curve in the planar coordinates used by
the downstream geometry. -/
public theorem complex_projected_frontier_isSeparating
    {K : Set ℂ} (hK : IsCompact K) (hReg : K = closure (interior K))
    (hInt : IsConnected (interior K)) (hExt : IsConnected Kᶜ)
    {T : ℝ} (hT : 0 < T) (γ : AddCircle T → ℂ) (hγ : IsClosedEmbedding γ)
    (hRange : range γ = frontier K) :
    let E := complexToSchoenfliesPlane.toHomeomorph
    let C := E '' range γ
    IsSeparating C ∧ inside C = E '' interior K ∧ outside C = E '' Kᶜ := by
  intro E C
  let P := E '' K
  have hP : IsCompact P := hK.image E.continuous
  have hI : IsConnected (interior P) :=
    E.image_interior K ▸ hInt.image _ E.continuous.continuousOn
  have hO : IsConnected Pᶜ := E.image_compl K ▸ hExt.image _ E.continuous.continuousOn
  have hRegular : P = closure (interior P) := calc
    _ = E '' closure (interior K) := congrArg (fun S ↦ E '' S) hReg
    _ = closure (E '' interior K) := E.image_closure _
    _ = _ := congrArg closure (E.image_interior K)
  have hC : C = frontier P := calc
    _ = E '' frontier K := congrArg (fun S ↦ E '' S) hRange
    _ = _ := E.image_frontier K
  have hJordan : IsJordanCurve C := by
    rw [show C = range (E ∘ γ) from (range_comp E γ).symm]
    exact isJordanCurve_range_addCircle hT _ (E.continuous.comp hγ.continuous)
      (E.injective.comp hγ.injective)
  obtain ⟨hSep,hin,hout⟩ := separating_frontier_of_connected_sides hP hRegular hI hO (hC ▸ hJordan)
  have hinC : inside C = interior P := by rw [hC]; exact hin
  have houtC : outside C = Pᶜ := by rw [hC]; exact hout
  exact ⟨hC.symm ▸ hSep,hinC.trans (E.image_interior K).symm,houtC.trans (E.image_compl K).symm⟩

end LeanGeometry.Ilmanen1995
