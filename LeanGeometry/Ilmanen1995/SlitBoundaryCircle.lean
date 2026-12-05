module

public import LeanGeometry.Ilmanen1995.SlitBoundaryHalfEdges
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! # The circle topology of one slit boundary cycle -/

namespace LeanGeometry.Ilmanen1995

open Equiv Function Set Topology

local notation "I" => unitInterval

private theorem addCircle_finRotate_end {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (((i.val : ℝ)+1 : ℝ) : AddCircle (n : ℝ)) =
      (((finRotate n i).val : ℝ) : AddCircle (n : ℝ)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  by_cases hi : i.val < m
  · have h : finRotate (m+1) i = ⟨i.val+1,Nat.succ_lt_succ hi⟩ := finRotate_of_lt hi
    rw [h]
    push_cast
    rfl
  · have hv : i.val = m := by have := i.isLt; omega
    have he : i = Fin.last m := Fin.ext hv
    rw [he,finRotate_last]
    simp only [Fin.val_last,Fin.val_zero,Nat.cast_zero]
    change (((m : ℝ)+1 : ℝ) : AddCircle ((m+1 : ℕ) : ℝ)) =
      ((0 : ℝ) : AddCircle ((m+1 : ℕ) : ℝ))
    rw [← Nat.cast_succ,AddCircle.coe_period,AddCircle.coe_zero]

private theorem addCircle_halfOpen_param_injective {n : ℕ} (hn : 0 < n) {i j : Fin n}
    {s t : I} (hs : (s : ℝ) < 1) (ht : (t : ℝ) < 1)
    (h : (((i.val : ℝ)+(s : ℝ) : ℝ) : AddCircle (n : ℝ)) =
      (((j.val : ℝ)+(t : ℝ) : ℝ) : AddCircle (n : ℝ))) : i = j ∧ s = t := by
  let _ : Fact (0 < (n : ℝ)) := ⟨by exact_mod_cast hn⟩
  have bound (i : Fin n) (s : I) (hs : (s : ℝ) < 1) :
      (i.val : ℝ)+(s : ℝ) ∈ Ico (0 : ℝ) (0+(n : ℝ)) := by
    have hi : (i.val : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
    exact ⟨add_nonneg (Nat.cast_nonneg _) s.property.1,by linarith⟩
  have hR := (AddCircle.coe_eq_coe_iff_of_mem_Ico (bound i s hs) (bound j t ht)).mp h
  have hI : i = j := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : (i.val : ℝ)+1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
      linarith [t.property.1]
    · have hgt' : (j.val : ℝ)+1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
      linarith [s.property.1]
  exact ⟨hI,Subtype.ext (by rw [hI] at hR; linarith)⟩

/-- Each finite cut-open occurrence cycle is a topological circle.
The circumference is its number of occurrence intervals; the chart
uses the cyclic index plus the original unit parameter. It does not
identify different visits merely because their material points agree. -/
public theorem exists_slitBoundary_cycle_homeomorph_addCircle
    {D : Type*} [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    (next : Perm D) (c : EdgeSideOrbit next) :
    ∃ n : ℕ, 0 < n ∧ ∃ e : Fin n ≃ {d // edgeSideOrbitOf next d = c},
      ∃ H : {x : SlitBoundaryOccurrence next // slitBoundaryCycle next x = c} ≃ₜ AddCircle (n : ℝ),
        (∀ i, (e (finRotate n i)).val = next (e i).val) ∧
        ∀ i (t : I), H ⟨slitBoundaryPoint next (e i).val t,(e i).property⟩ =
          (((i.val : ℝ)+(t : ℝ) : ℝ) : AddCircle (n : ℝ)) := by
  classical
  obtain ⟨n,hn,e,he⟩ := exists_finite_closed_edgeSideOrbit next c
  let _ : Fact (0 < (n : ℝ)) := ⟨by exact_mod_cast hn⟩
  let O := {d // edgeSideOrbitOf next d = c}
  let C := {x : SlitBoundaryOccurrence next // slitBoundaryCycle next x = c}
  let arc (d : D) (t : I) : AddCircle (n : ℝ) :=
    if hd : edgeSideOrbitOf next d = c then
      (((e.symm ⟨d,hd⟩).val : ℝ)+(t : ℝ) : ℝ) else 0
  have hArc (i : Fin n) (t : I) :
      arc (e i).val t = (((i.val : ℝ)+(t : ℝ) : ℝ) : AddCircle (n : ℝ)) := by
    simp only [arc,dite_eq_left (e i).property,e.symm_apply_apply]
  have hEnd (d : D) : arc d 1 = arc (next d) 0 := by
    by_cases hd : edgeSideOrbitOf next d = c
    · obtain ⟨i,hi⟩ := e.surjective (⟨d,hd⟩ : O)
      have hI : (e i).val = d := congrArg Subtype.val hi
      rw [← hI,← he i,hArc,hArc]
      change (((i.val : ℝ)+1 : ℝ) : AddCircle (n : ℝ)) =
        ((((finRotate n i).val : ℝ)+0 : ℝ) : AddCircle (n : ℝ))
      rw [add_zero]
      exact addCircle_finRotate_end hn i
    · have hn' : edgeSideOrbitOf next (next d) ≠ c := by simpa only [edgeSideOrbitOf_successor]
      simp only [arc,dite_eq_right hd,dite_eq_right hn']
  let proj := slitBoundaryProjection next arc hEnd
  let map (x : C) := proj x.val
  have hC (d : D) : Continuous (arc d) := by
    by_cases hd : edgeSideOrbitOf next d = c
    · obtain ⟨i,hi⟩ := e.surjective (⟨d,hd⟩ : O)
      have hI : (e i).val = d := congrArg Subtype.val hi
      rw [← hI,funext (hArc i)]
      exact (AddCircle.continuous_mk' _).comp (continuous_const.add continuous_subtype_val)
    · simp only [arc,dite_eq_right hd]
      exact continuous_const
  have hMap : Continuous map := (continuous_slitBoundaryProjection next arc hEnd hC).comp continuous_subtype_val
  have hRead (i : Fin n) (t : I) : map ⟨slitBoundaryPoint next (e i).val t,(e i).property⟩ =
      (((i.val : ℝ)+(t : ℝ) : ℝ) : AddCircle (n : ℝ)) := hArc i t
  have hNorm (z : C) : ∃ i : Fin n, ∃ t : I, (t : ℝ) < 1 ∧
      z.val = slitBoundaryPoint next (e i).val t := by
    obtain ⟨⟨d,t⟩,hz⟩ := Quotient.exists_rep z.val
    have hd : edgeSideOrbitOf next d = c := by
      have h := z.property
      rw [← hz] at h
      exact h
    obtain ⟨i,hi⟩ := e.surjective (⟨d,hd⟩ : O)
    have hI : (e i).val = d := congrArg Subtype.val hi
    have hz' : slitBoundaryPoint next (e i).val t = z.val := by rw [hI]; exact hz
    by_cases ht : t = 1
    · refine ⟨finRotate n i,0,zero_lt_one,?_⟩
      rw [← hz',ht,he,slitBoundaryPoint_end]
      rfl
    · exact ⟨i,t,t.property.2.lt_of_ne (fun h ↦ ht (Subtype.ext h)),hz'.symm⟩
  have hI : Injective map := by
    intro x y hxy
    obtain ⟨i,s,hs,hx⟩ := hNorm x
    obtain ⟨j,t,ht,hy⟩ := hNorm y
    have hx' : x = ⟨slitBoundaryPoint next (e i).val s,(e i).property⟩ := Subtype.ext hx
    have hy' : y = ⟨slitBoundaryPoint next (e j).val t,(e j).property⟩ := Subtype.ext hy
    rw [hx',hy',hRead,hRead] at hxy
    obtain ⟨rfl,rfl⟩ := addCircle_halfOpen_param_injective hn hs ht hxy
    exact hx'.trans hy'.symm
  have hS : Surjective map := by
    intro y
    let x := (AddCircle.equivIco (n : ℝ) 0 y).val
    have hx : x ∈ Ico (0 : ℝ) (n : ℝ) := by
      simpa only [zero_add] using (AddCircle.equivIco (n : ℝ) 0 y).property
    let d := ⌊x⌋₊
    have hd : (d : ℝ) ≤ x := Nat.floor_le hx.1
    have hd' : x < (d : ℝ)+1 := Nat.lt_floor_add_one x
    let i : Fin n := ⟨d,by exact_mod_cast hd.trans_lt hx.2⟩
    let t : I := ⟨x-d,sub_nonneg.mpr hd,by linarith⟩
    refine ⟨⟨slitBoundaryPoint next (e i).val t,(e i).property⟩,?_⟩
    rw [hRead]
    have hx' : (i.val : ℝ)+(t : ℝ) = x := by dsimp [i,t]; ring
    rw [hx']
    exact AddCircle.coe_equivIco
  let _ : TopologicalSpace (EdgeSideOrbit next) := ⊥
  let _ : DiscreteTopology (EdgeSideOrbit next) := discreteTopology_bot _
  have hCycleC : Continuous (slitBoundaryCycle next) :=
    continuous_slitBoundaryProjection _ _ _ (fun _ ↦ continuous_const)
  have hCl : IsClosed {z : SlitBoundaryOccurrence next | slitBoundaryCycle next z = c} :=
    (isClosed_singleton (x := c)).preimage hCycleC
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hCl.isCompact
  let H := (Equiv.ofBijective map ⟨hI,hS⟩).toHomeomorphOfContinuousClosed hMap hMap.isClosedMap
  exact ⟨n,hn,e,H,he,hRead⟩

end LeanGeometry.Ilmanen1995
