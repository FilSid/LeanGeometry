module

public import LeanGeometry.Ilmanen1995.MaterialSubchordSides
public import LeanGeometry.Ilmanen1995.TriangleTangentCones
import all LeanGeometry.Ilmanen1995.CurvedTriangleGaussBonnet
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.Banach

/-! # The three strata of the closed reference triangle -/

namespace LeanGeometry.Ilmanen1995

open Set Topology
open scoped unitInterval

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

private theorem interior_standard_triangle_strict {z : Plane} (hz : z ∈ interior Δ) :
    0 < z.1 ∧ 0 < z.2 ∧ z.1+z.2 < 1 := by
  have h₁ : Δ ⊆ (Prod.fst : Plane → ℝ) ⁻¹' Icc 0 1 := fun _ hz ↦ hz.1
  have h₂ : Δ ⊆ (Prod.snd : Plane → ℝ) ⁻¹' Ici 0 := fun _ hz ↦ hz.2.1
  let A : Plane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  have hA : Function.Surjective A := fun x ↦ ⟨(x,0), by simp [A]⟩
  have hAO : IsOpenMap A := A.isOpenMap hA
  have h₃ : Δ ⊆ A ⁻¹' Iic 1 := by
    intro z hz
    change z.1+z.2≤1
    linarith [hz.2.2]
  have hx := isOpenMap_fst.interior_preimage_subset_preimage_interior (interior_mono h₁ hz)
  have hy := isOpenMap_snd.interior_preimage_subset_preimage_interior (interior_mono h₂ hz)
  have hs := hAO.interior_preimage_subset_preimage_interior (interior_mono h₃ hz)
  rw [interior_Icc] at hx
  rw [interior_Ici] at hy
  rw [interior_Iic] at hs
  exact ⟨hx.1,hy,hs⟩

private theorem mem_referenceTriangle_iff (z : Plane) :
    z ∈ Δ ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1 := by
  change ((0 ≤ z.1 ∧ z.1 ≤ 1) ∧ (0 ≤ z.2 ∧ z.2 ≤ 1-z.1)) ↔ _
  constructor
  · rintro ⟨⟨hx,_⟩,hy,hxy⟩
    exact ⟨hx,hy,by linarith⟩
  · rintro ⟨hx,hy,hxy⟩
    exact ⟨⟨hx,by linarith⟩,hy,by linarith⟩

private theorem mem_referenceTriangleInterior_iff (z : Plane) :
    z ∈ interior Δ ↔ 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < 1 := by
  refine ⟨interior_standard_triangle_strict,?_⟩
  intro h
  have hO : IsOpen {w : Plane | 0 < w.1 ∧ 0 < w.2 ∧ w.1+w.2 < 1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have hSub : {w : Plane | 0 < w.1 ∧ 0 < w.2 ∧ w.1+w.2 < 1} ⊆ Δ := by
    intro x hx
    exact (mem_referenceTriangle_iff x).mpr ⟨le_of_lt hx.1,le_of_lt hx.2.1,le_of_lt hx.2.2⟩
  exact interior_maximal hSub hO h

/-- A face parameter is either a corner, a point strictly within a side,
or a point in the open triangle. -/
public theorem standardTriangle_mem_corner_or_openSide_or_interior {z : Plane} (hz : z ∈ Δ) :
    (∃ j, z = referenceTriangleCorner j) ∨
      (∃ (j : Fin 3) (t : I), t.val ∈ Ioo 0 1 ∧ z = (closedCoordinateTriangleSide j t).val) ∨
      z ∈ interior Δ := by
  obtain ⟨hx,hy,hxy⟩ := (mem_referenceTriangle_iff z).mp hz
  by_cases h₁ : z.1 = 0
  · rcases eq_or_lt_of_le hy with h₂ | h₂
    · exact Or.inl ⟨0,Prod.ext h₁ h₂.symm⟩
    · have hy' : z.2 ≤ 1 := by linarith
      rcases eq_or_lt_of_le hy' with h₃ | h₃
      · exact Or.inl ⟨2,Prod.ext h₁ h₃⟩
      · let t : I := ⟨1-z.2,⟨sub_nonneg.mpr hy',by linarith⟩⟩
        exact Or.inr (Or.inl ⟨2,t,⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩,
          Prod.ext h₁ (sub_sub_cancel 1 z.2).symm⟩)
  · have hx' : 0 < z.1 := lt_of_le_of_ne hx (Ne.symm h₁)
    rcases eq_or_lt_of_le hy with h₂ | h₂
    · have hx₁ : z.1 ≤ 1 := by linarith
      rcases eq_or_lt_of_le hx₁ with h₃ | h₃
      · exact Or.inl ⟨1,Prod.ext h₃ h₂.symm⟩
      · exact Or.inr (Or.inl ⟨0,⟨z.1,hx,hx₁⟩,⟨hx',h₃⟩,Prod.ext rfl h₂.symm⟩)
    · rcases eq_or_lt_of_le hxy with h₃ | h₃
      · have hy₁ : z.2 < 1 := by linarith
        refine Or.inr (Or.inl ⟨1,⟨z.2,hy,hy₁.le⟩,⟨h₂,hy₁⟩,?_⟩)
        change z = (1-z.2,z.2)
        exact Prod.ext (by linarith) rfl
      · exact Or.inr (Or.inr ((mem_referenceTriangleInterior_iff z).mpr ⟨hx',h₂,h₃⟩))

/-- Both endpoint identities for the cyclic reference side order. -/
@[simp] public theorem coordinateTriangleEdge_end_zero (j : Fin 3) :
    coordinateTriangleEdge j 0 = referenceTriangleCorner j := by
  fin_cases j <;> norm_num [coordinateTriangleEdge,referenceTriangleCorner]

@[simp] public theorem coordinateTriangleEdge_end_one (j : Fin 3) :
    coordinateTriangleEdge j 1 = referenceTriangleCorner (j+1) := by
  fin_cases j <;> norm_num [coordinateTriangleEdge,referenceTriangleCorner]

/-- Open sides contain neither a reference corner nor an open face point. -/
public theorem strictSide_ne_referenceCorner (j l : Fin 3) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    coordinateTriangleEdge j t ≠ referenceTriangleCorner l := by
  intro h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have ht₀ : 0 < t := ht.1
  have ht₁ : t < 1 := ht.2
  fin_cases j <;> fin_cases l
  all_goals simp [coordinateTriangleEdge,referenceTriangleCorner] at h₁ h₂
  all_goals linarith

/-- At open-side parameters a reference side, and its parameter, are unique. -/
public theorem strictSide_eq_iff {i j : Fin 3} {s t : ℝ}
    (hs : s ∈ Ioo 0 1) :
    coordinateTriangleEdge i s = coordinateTriangleEdge j t ↔ i = j ∧ s = t := by
  refine ⟨?_,fun h ↦ by rw [h.1,h.2]⟩
  intro h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  fin_cases i <;> fin_cases j <;> norm_num [coordinateTriangleEdge] at h₁ h₂ ⊢ <;>
    linarith [hs.1,hs.2]

public theorem referenceCorner_not_mem_standardTriangle_interior (j : Fin 3) :
    referenceTriangleCorner j ∉ interior Δ := by
  intro h
  have h' := (mem_referenceTriangleInterior_iff _).mp h
  fin_cases j <;> norm_num [referenceTriangleCorner] at h'

/-- The reference triangle is the closure of its open face. -/
public theorem closure_interior_standardTriangle : closure (interior Δ) = Δ := by
  have h : (interior Δ).Nonempty :=
    ⟨(1/3,1/3),(mem_referenceTriangleInterior_iff _).mpr (by norm_num)⟩
  rw [convex_standardCoordinateTriangle.closure_interior_eq_closure_of_nonempty_interior h,
    isCompact_standardCoordinateTriangle.isClosed.closure_eq]

end LeanGeometry.Ilmanen1995
