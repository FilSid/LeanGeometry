module

public import LeanGeometry.Ilmanen1995.FiniteRadialSlitPatches
import Mathlib.Tactic.Linarith

/-! # The open sectors and their exact closed radial patches -/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set Topology

local notation "S¹" => AddCircle (1 : ℝ)
local notation "phase" => ((↑) : ℝ → S¹)

private noncomputable def realSlitPolar (base : Circle) (w : ℝ × ℝ) : ℂ :=
  w.1 • ((slitRayDirection base (w.2 : S¹) : Circle) : ℂ)

private theorem continuous_realSlitPolar (base : Circle) : Continuous (realSlitPolar base) :=
  continuous_fst.smul ((continuous_subtype_val.comp (slitRayDirection base).continuous).comp
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd))

/-- The open patch between two consecutive material ray phases. Both
the outer circle and the two boundary rays are removed. -/
@[expose] public noncomputable def slitOpenRadialSector (base : Circle) (r a b : ℝ) : Set ℂ :=
  (fun w : ℝ × ℝ ↦ w.1 • ((slitRayDirection base (w.2 : S¹) : Circle) : ℂ)) ''
    (Ioo 0 r ×ˢ Ioo a b)

private theorem slitClosedSector_eq_realSlitPolar (base : Circle) (r a b : ℝ) :
    slitClosedRadialSector base r a b = realSlitPolar base '' (Icc 0 r ×ˢ Icc a b) := by
  apply subset_antisymm
  · rintro _ ⟨⟨s,θ⟩,⟨hs,t,ht,rfl⟩,rfl⟩
    exact ⟨(s,t),⟨hs,ht⟩,rfl⟩
  · rintro _ ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩
    exact ⟨(s,(t : S¹)),⟨hs,t,ht,rfl⟩,rfl⟩

public theorem isCompact_slitClosedRadialSector (base : Circle) (r a b : ℝ) :
    IsCompact (slitClosedRadialSector base r a b) := by
  rw [slitClosedSector_eq_realSlitPolar]
  exact (isCompact_Icc.prod isCompact_Icc).image (continuous_realSlitPolar base)

/-- The closed material sector is exactly the closure of its open
sector, also for the sector whose endpoint phases differ by one period. -/
public theorem closure_slitOpenRadialSector (base : Circle) {r a b : ℝ} (hr : 0 < r) (hab : a < b) :
    closure (slitOpenRadialSector base r a b) = slitClosedRadialSector base r a b := by
  change closure (realSlitPolar base '' (Ioo 0 r ×ˢ Ioo a b)) = _
  rw [slitClosedSector_eq_realSlitPolar]
  have hClose : closure (Ioo 0 r ×ˢ Ioo a b) = Icc 0 r ×ˢ Icc a b := by
    rw [closure_prod_eq, closure_Ioo (ne_of_lt hr), closure_Ioo hab.ne]
  exact (closure_minimal (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    ((isCompact_Icc.prod isCompact_Icc).image (continuous_realSlitPolar base)).isClosed).antisymm
    (hClose ▸ image_closure_subset_closure_image (continuous_realSlitPolar base))

/-- Each real open angular interval gives a nonempty connected physical
sector, regardless of the number of rays. -/
public theorem isConnected_slitOpenRadialSector (base : Circle) {r a b : ℝ} (hr : 0 < r) (hab : a < b) :
    IsConnected (slitOpenRadialSector base r a b) := by
  change IsConnected (realSlitPolar base '' (Ioo 0 r ×ˢ Ioo a b))
  exact ((isConnected_Ioo hr).prod (isConnected_Ioo hab)).image _ (continuous_realSlitPolar base).continuousOn

/-- All coordinates of the open sector have radius strictly below the
chart radius. -/
public theorem slitOpenRadialSector_subset_ball (base : Circle) (r a b : ℝ) :
    slitOpenRadialSector base r a b ⊆ ball (0 : ℂ) r := by
  rintro _ ⟨⟨s,t⟩,⟨hs,_⟩,rfl⟩
  change s • ((slitRayDirection base (t : S¹) : Circle) : ℂ) ∈ _
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hs.1,Circle.norm_coe,mul_one]
  exact hs.2

/-- Every closed sector lies in the closed ball used for the radial
patches. -/
public theorem slitClosedRadialSector_subset_closedBall (base : Circle) (r a b : ℝ) :
    slitClosedRadialSector base r a b ⊆ closedBall (0 : ℂ) r := by
  rintro _ ⟨⟨s,t⟩,⟨hs,_⟩,rfl⟩
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,Circle.norm_coe,mul_one]
  exact hs.2

/-- Shrinking the chart radius truncates each original material ray at
exactly the new radius, without changing any ray label. -/
public theorem slitRadialRays_inter_closedBall (base : Circle) {r R : ℝ} (hrR : r ≤ R) (A : Set S¹) :
    slitRadialRays base R A ∩ closedBall (0 : ℂ) r = slitRadialRays base r A := by
  apply subset_antisymm
  · rintro _ ⟨⟨⟨s,t⟩,⟨hs,hθ⟩,rfl⟩,hz⟩
    have hsr : s ≤ r := by
      simpa only [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,
        Circle.norm_coe,mul_one] using hz
    exact ⟨(s,t),⟨⟨hs.1,hsr⟩,hθ⟩,rfl⟩
  · rintro _ ⟨⟨s,t⟩,⟨hs,hθ⟩,rfl⟩
    refine ⟨⟨(s,t),⟨⟨hs.1,hs.2.trans hrR⟩,hθ⟩,rfl⟩,?_⟩
    simpa only [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,
      Circle.norm_coe,mul_one] using hs.2

/-- The cyclic phase labels of the actual outgoing material rays. -/
@[expose] public def slitNodalRayPhases {m : ℕ} (nodes : Fin (m+1) → ℝ) : Set S¹ :=
  range fun i : Fin m ↦ (nodes i.castSucc : S¹)

private theorem slitSectorEndpointPhases_subset_nodal {m : ℕ} {nodes : Fin (m+1) → ℝ}
    (hStart : nodes 0 = 0) (hEnd : nodes (Fin.last m) = 1) (i : Fin m) :
    slitSectorEndpointPhases nodes i ⊆ slitNodalRayPhases nodes := by
  intro t ht
  rcases ht with ht | ht
  · exact ⟨i,ht.symm⟩
  · change t = (nodes i.succ : S¹) at ht
    subst t
    by_cases h : i.val + 1 < m
    · refine ⟨⟨i.val+1,h⟩,?_⟩
      rfl
    · have hLast : i.succ = Fin.last m := by
        apply Fin.ext
        have hi := i.isLt
        change i.val+1 = m
        omega
      let j : Fin m := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
      refine ⟨j,?_⟩
      have hj : j.castSucc = 0 := rfl
      change (nodes j.castSucc : S¹) = (nodes i.succ : S¹)
      rw [hj,hLast,hStart,hEnd,AddCircle.coe_period]
      rfl

/-- Two different sectors meet only along the actual common endpoint
rays, with the center included even for nonconsecutive sectors. -/
public theorem slitClosedRadialSectors_inter {m : ℕ} (nodes : Fin (m+1) → ℝ) (hMon : StrictMono nodes)
    (hStart : nodes 0 = 0) (hEnd : nodes (Fin.last m) = 1)
    (base : Circle) {r : ℝ} (hr : 0 ≤ r) {i j : Fin m} (hij : i ≠ j) :
    slitClosedRadialSector base r (nodes i.castSucc) (nodes i.succ) ∩
      slitClosedRadialSector base r (nodes j.castSucc) (nodes j.succ) =
      {0} ∪ slitRadialRays base r (slitSectorEndpointPhases nodes i ∩ slitSectorEndpointPhases nodes j) := by
  have hLo (i : Fin m) : 0 ≤ nodes i.castSucc := hStart ▸ hMon.monotone (Fin.zero_le _)
  have hHi (i : Fin m) : nodes i.succ ≤ 1 := hEnd ▸ hMon.monotone (Fin.le_last _)
  have hMid (i : Fin m) : nodes i.castSucc ≤ nodes i.succ := hMon.monotone Fin.castSucc_lt_succ.le
  have hOrder : nodes i.succ ≤ nodes j.castSucc ∨ nodes j.succ ≤ nodes i.castSucc := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (hMon.monotone (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt h))
    · exact Or.inr (hMon.monotone (show j.succ ≤ i.castSucc from Nat.succ_le_of_lt h))
  exact slitClosedRadialSector_inter_eq_endpointRays base hr
    (hLo i) (hHi i) (hLo j) (hHi j) (hMid i) (hMid j) hOrder

private theorem slitNodalRays_contains_zero {m : ℕ} (hm : 0 < m) (nodes : Fin (m+1) → ℝ)
    (base : Circle) {r : ℝ} (hr : 0 ≤ r) : 0 ∈ slitRadialRays base r (slitNodalRayPhases nodes) := by
  let j : Fin m := ⟨0,hm⟩
  exact ⟨(0,(nodes j.castSucc : S¹)),⟨⟨le_rfl,hr⟩,j,rfl⟩,zero_smul _ _⟩

private theorem slitOpenSector_disjoint_rays {m : ℕ} (nodes : Fin (m+1) → ℝ) (hMon : StrictMono nodes)
    (hStart : nodes 0 = 0) (hEnd : nodes (Fin.last m) = 1) (base : Circle) (r : ℝ) (i : Fin m) :
    Disjoint (slitOpenRadialSector base r (nodes i.castSucc) (nodes i.succ))
      (slitRadialRays base r (slitNodalRayPhases nodes)) := by
  apply disjoint_left.mpr
  rintro _ ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩ ⟨⟨u,θ⟩,⟨hu,j,rfl⟩,he⟩
  have heq : u • ((slitRayDirection base (nodes j.castSucc : S¹) : Circle) : ℂ) =
      s • ((slitRayDirection base (t : S¹) : Circle) : ℂ) := he
  have hUs : u = s := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1,abs_of_pos hs.1,Circle.norm_coe,mul_one]
      using congrArg norm heq
  have hPhase : (nodes j.castSucc : S¹) = (t : S¹) :=
    (slitRayDirection base).injective (Circle.coe_injective
      (smul_right_injective ℂ hs.1.ne' (hUs ▸ heq)))
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hL (k : Fin (m+1)) : 0 ≤ nodes k := hStart ▸ hMon.monotone (Fin.zero_le _)
  have hR (k : Fin (m+1)) : nodes k ≤ 1 := hEnd ▸ hMon.monotone (Fin.le_last _)
  have hM : nodes j.castSucc ∈ Ico (0 : ℝ) (0+1) := by
    rw [zero_add]
    exact ⟨hL _, (hMon Fin.castSucc_lt_succ).trans_le (hR _)⟩
  have hT : t ∈ Ico (0 : ℝ) (0+1) := by
    rw [zero_add]
    exact ⟨(hL _).trans ht.1.le,ht.2.trans_le (hR _)⟩
  have hEq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hM hT).mp hPhase
  have hilo := hMon.lt_iff_lt.mp (hEq ▸ ht.1)
  have hihi := hMon.lt_iff_lt.mp (hEq ▸ ht.2)
  change i.val < j.val at hilo
  change j.val < i.val + 1 at hihi
  omega

/-- Removing the true nodal ray traces from the open chart disk gives
exactly the union of the physical open sectors. -/
public theorem iUnion_slitOpenRadialSector_eq_ball_sdiff {m : ℕ} (hm : 0 < m)
    (nodes : Fin (m+1) → ℝ) (hMon : StrictMono nodes)
    (hStart : nodes 0 = 0) (hEnd : nodes (Fin.last m) = 1) (base : Circle) {r : ℝ} (hr : 0 < r) :
    (⋃ i : Fin m, slitOpenRadialSector base r (nodes i.castSucc) (nodes i.succ)) =
     ball (0 : ℂ) r \ slitRadialRays base r (slitNodalRayPhases nodes) := by
  apply subset_antisymm
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact ⟨slitOpenRadialSector_subset_ball _ _ _ _ hi,
      (disjoint_left.mp (slitOpenSector_disjoint_rays nodes hMon hStart hEnd base r i)) hi⟩
  · rintro z ⟨hz,hRay⟩
    have hz' : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
    rw [← iUnion_slitClosedRadialSector_eq_closedBall base hr.le nodes hMon hStart hEnd] at hz'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz'
    rw [slitClosedSector_eq_realSlitPolar] at hi
    obtain ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩ := hi
    have hSpos : 0 < s := lt_of_le_of_ne hs.1 (fun h ↦ hRay
      (by simpa [realSlitPolar,← h] using slitNodalRays_contains_zero hm nodes base hr.le))
    have hSlt : s < r := by
      simpa only [realSlitPolar,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,
        Circle.norm_coe,mul_one] using hz
    have hN : (t : S¹) ∉ slitNodalRayPhases nodes := fun ht ↦ hRay ⟨(s,(t : S¹)),⟨hs,ht⟩,rfl⟩
    have hT₀ : nodes i.castSucc < t := lt_of_le_of_ne ht.1 (fun h ↦ hN ⟨i,congrArg phase h⟩)
    have hT₁ : t < nodes i.succ := lt_of_le_of_ne ht.2 (fun h ↦ hN
      (slitSectorEndpointPhases_subset_nodal hStart hEnd i (Or.inr (congrArg phase h))))
    exact mem_iUnion.mpr ⟨i,(s,t),⟨⟨hSpos,hSlt⟩,hT₀,hT₁⟩,rfl⟩

private theorem isClosed_slitNodalRays {m : ℕ} (nodes : Fin (m+1) → ℝ) (base : Circle) (r : ℝ) :
    IsClosed (slitRadialRays base r (slitNodalRayPhases nodes)) := by
  have hFin : (slitNodalRayPhases nodes).Finite := finite_range _
  apply IsCompact.isClosed
  apply (isCompact_Icc.prod hFin.isCompact).image
  exact continuous_fst.smul ((continuous_subtype_val.comp (slitRayDirection base).continuous).comp continuous_snd)

private theorem slitClosedSectors_inter_subset_rays {m : ℕ} (hm : 0 < m)
    (nodes : Fin (m+1) → ℝ) (hMon : StrictMono nodes)
    (hStart : nodes 0 = 0) (hEnd : nodes (Fin.last m) = 1) (base : Circle) {r : ℝ} (hr : 0 ≤ r)
    {i j : Fin m} (hij : i ≠ j) :
    slitClosedRadialSector base r (nodes i.castSucc) (nodes i.succ) ∩
      slitClosedRadialSector base r (nodes j.castSucc) (nodes j.succ) ⊆
      slitRadialRays base r (slitNodalRayPhases nodes) := by
  rw [slitClosedRadialSectors_inter nodes hMon hStart hEnd base hr hij]
  apply union_subset
  · rintro _ rfl
    exact slitNodalRays_contains_zero hm nodes base hr
  · exact image_mono (prod_mono_right (inter_subset_left.trans
      (slitSectorEndpointPhases_subset_nodal hStart hEnd i)))

/-- Each sector is open in the actual coordinate plane. Its complement
in the ball consists exactly of the nodal rays and the other closed sectors. -/
public theorem isOpen_slitOpenRadialSector {m : ℕ} (hm : 0 < m) (nodes : Fin (m+1) → ℝ)
    (hMon : StrictMono nodes) (hStart : nodes 0 = 0) (hEnd : nodes (Fin.last m) = 1) (base : Circle)
    {r : ℝ} (hr : 0 < r) (i : Fin m) : IsOpen (slitOpenRadialSector base r (nodes i.castSucc) (nodes i.succ)) := by
  let O (j : Fin m) := slitOpenRadialSector base r (nodes j.castSucc) (nodes j.succ)
  let P (j : Fin m) := slitClosedRadialSector base r (nodes j.castSucc) (nodes j.succ)
  let N := slitRadialRays base r (slitNodalRayPhases nodes)
  have hOP (j : Fin m) : O j ⊆ P j := by
    change O j ⊆ slitClosedRadialSector base r (nodes j.castSucc) (nodes j.succ)
    rw [← closure_slitOpenRadialSector base hr (hMon Fin.castSucc_lt_succ)]
    exact subset_closure
  have hEq : O i = ball (0 : ℂ) r \ (N ∪ ⋃ j : {j // j ≠ i}, P j.val) := by
    apply subset_antisymm
    · intro z hz
      have hNr := disjoint_left.mp (slitOpenSector_disjoint_rays nodes hMon hStart hEnd base r i) hz
      refine ⟨slitOpenRadialSector_subset_ball _ _ _ _ hz,?_⟩
      rintro (hn|hn)
      · exact hNr hn
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hn
        exact hNr (slitClosedSectors_inter_subset_rays hm nodes hMon hStart hEnd base hr.le
          (Ne.symm j.property) ⟨hOP i hz,hj⟩)
    · rintro z ⟨hz,hn⟩
      have hu : z ∈ ball (0 : ℂ) r \ N := ⟨hz,fun h ↦ hn (Or.inl h)⟩
      rw [← iUnion_slitOpenRadialSector_eq_ball_sdiff hm nodes hMon hStart hEnd base hr] at hu
      obtain ⟨j,hj⟩ := mem_iUnion.mp hu
      by_cases hej : j = i
      · exact hej ▸ hj
      · exact (hn (Or.inr (mem_iUnion.mpr ⟨⟨j,hej⟩,hOP j hj⟩))).elim
  change IsOpen (O i)
  rw [hEq]
  exact isOpen_ball.sdiff ((isClosed_slitNodalRays nodes base r).union
    (isClosed_iUnion_of_finite fun _ ↦ (isCompact_slitClosedRadialSector _ _ _ _).isClosed))

/-- The open sectors form a pairwise disjoint family. -/
public theorem pairwise_disjoint_slitOpenRadialSector {m : ℕ} (hm : 0 < m) (nodes : Fin (m+1) → ℝ)
    (hMon : StrictMono nodes) (hStart : nodes 0 = 0) (hEnd : nodes (Fin.last m) = 1)
    (base : Circle) {r : ℝ} (hr : 0 < r) :
    Pairwise (Disjoint on fun i : Fin m ↦ slitOpenRadialSector base r (nodes i.castSucc) (nodes i.succ)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro z hz hz'
  have hOP (k : Fin m) :
      slitOpenRadialSector base r (nodes k.castSucc) (nodes k.succ) ⊆
        slitClosedRadialSector base r (nodes k.castSucc) (nodes k.succ) :=
    (closure_slitOpenRadialSector base hr (hMon Fin.castSucc_lt_succ)) ▸ subset_closure
  exact disjoint_left.mp (slitOpenSector_disjoint_rays nodes hMon hStart hEnd base r i) hz
    (slitClosedSectors_inter_subset_rays hm nodes hMon hStart hEnd base hr.le hij ⟨hOP i hz,hOP j hz'⟩)

end LeanGeometry.Ilmanen1995
