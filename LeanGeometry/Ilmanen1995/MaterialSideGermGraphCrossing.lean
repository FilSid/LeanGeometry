module

public import LeanGeometry.Ilmanen1995.MaterialSideGermGraphRayLabels
public import LeanGeometry.Ilmanen1995.RegularBallFinalCrossingPatches

/-! # Actual common-subdivision ray labels in a rectangular crossing chart -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology

local notation "Plane" => ℝ × ℝ

/-- The four coordinate rays in the actual crossing chart. A true first
flag selects the vertical axis, and a true second flag selects the
positive coordinate direction. -/
@[expose] public def crossingChartSignedAxisPoint (r : Bool × Bool) (t : ℝ) : Plane :=
  crossingChartAxisPoint r.1 (if r.2 then t else -t)

private theorem signedAxisPoint_zero (r : Bool × Bool) : crossingChartSignedAxisPoint r 0 = 0 := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> simp [crossingChartSignedAxisPoint,crossingChartAxisPoint]

private theorem signedAxisPoint_ne_origin (r : Bool × Bool) {t : ℝ} (ht : 0 < t) :
    crossingChartSignedAxisPoint r t ≠ 0 := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> simp [crossingChartSignedAxisPoint,crossingChartAxisPoint,ht.ne']

private theorem continuous_signedAxisPoint (r : Bool × Bool) :
    Continuous (crossingChartSignedAxisPoint r) := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b
  · change Continuous (fun t : ℝ ↦ (-t,(0 : ℝ)))
    fun_prop
  · change Continuous (fun t : ℝ ↦ (t,(0 : ℝ)))
    fun_prop
  · change Continuous (fun t : ℝ ↦ ((0 : ℝ),-t))
    fun_prop
  · change Continuous (fun t : ℝ ↦ ((0 : ℝ),t))
    fun_prop

private theorem signedAxisPoint_mem_box {δ R t : ℝ} (hδR : δ < R) (hδ : 0 < δ)
    (r : Bool × Bool) (ht : t ∈ Icc 0 δ) :
    crossingChartSignedAxisPoint r t ∈ Ioo (-R) R ×ˢ Ioo (-R) R := by
  have hR := hδ.trans hδR
  have hp : t ∈ Ioo (-R) R := ⟨(neg_lt_zero.mpr hR).trans_le ht.1, ht.2.trans_lt hδR⟩
  have hn : -t ∈ Ioo (-R) R := ⟨neg_lt_neg hp.2,neg_lt.mp (by simpa only [neg_neg] using hp.1)⟩
  have hz : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hR,hR⟩
  rcases r with ⟨a,b⟩
  cases a <;> cases b
  exacts [⟨hn,hz⟩,⟨hp,hz⟩,⟨hz,hn⟩,⟨hz,hp⟩]

private theorem signedAxisPoint_label_eq_of_eq {r s : Bool × Bool} {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (h : crossingChartSignedAxisPoint r u = crossingChartSignedAxisPoint s v) :
    r = s := by
  rcases r with ⟨a,b⟩
  rcases s with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> first
    | rfl
    | simp only [crossingChartSignedAxisPoint,crossingChartAxisPoint,
        Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at h
      linarith [h.1,h.2]

private theorem signedAxisPoint_exists_of_box_axis {δ : ℝ} {z : Plane}
    (hz : z ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ) (h0 : z ≠ 0)
    (hAxis : z.1 = 0 ∨ z.2 = 0) :
    ∃ r : Bool × Bool, ∃ t ∈ Ioo 0 δ, crossingChartSignedAxisPoint r t = z := by
  rcases z with ⟨u,v⟩
  rcases hAxis with hu | hv
  · change u = 0 at hu
    subst u
    have hv : v ≠ 0 := fun h ↦ h0 (Prod.ext rfl h)
    rcases lt_or_gt_of_ne hv with h | h
    · exact ⟨(true,false),-v,⟨neg_pos.mpr h,neg_lt.mp hz.2.1⟩,
        by simp [crossingChartSignedAxisPoint,crossingChartAxisPoint]⟩
    · exact ⟨(true,true),v,⟨h,hz.2.2⟩,rfl⟩
  · change v = 0 at hv
    subst v
    have hu : u ≠ 0 := fun h ↦ h0 (Prod.ext h rfl)
    rcases lt_or_gt_of_ne hu with h | h
    · exact ⟨(false,false),-u,⟨neg_pos.mpr h,neg_lt.mp hz.1.1⟩,
        by simp [crossingChartSignedAxisPoint,crossingChartAxisPoint]⟩
    · exact ⟨(false,true),u,⟨h,hz.1.2⟩,rfl⟩

section Crossing

variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M]
  {γ : ι → ℝ → M} {marks : Set M} {n : ι → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}

local notation "Edge" => (Σ i : ι, Fin (n i))
local notation "G" => (⋃ d : Edge, periodicGraphClosedEdge γ p d)

/-- The four physical chart rays give a bijection to the actual
incident endpoint labels of the common subdivision. The ray tail
readout on every edge provides chart signs for the existing cyclic
crossing permutation. -/
public theorem MaterialIntervalSubdivision.exists_crossing_endpointEquiv
    (data : MaterialIntervalSubdivision γ marks n p)
    {κ : Type*} {B : κ → Set M} {i j : κ} {x : M} {f g : M → ℝ}
    (P : MaterialLevelCrossing B i j x f g) (hx : x ∈ periodicGraphVertices γ p)
    (hCarrier : ∀ z ∈ P.chart.source, z ∈ G ↔ z ∈ ⋃ k, B k)
    {δ : ℝ} (hδ : 0 < δ) (hδR : δ < P.radius) :
    ∃ e : (Bool × Bool) ≃ {d : Edge × Bool // periodicEdgeEndpoint γ p d = x},
      ∀ r, ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧
        MapsTo (fun t ↦ P.chart.symm (crossingChartSignedAxisPoint r t)) (Ioo 0 ε)
          (periodicGraphOpenEdge γ p (e r).val.1) := by
  let a := P.chart
  let ray (r : Bool × Bool) (t : ℝ) := a.symm (crossingChartSignedAxisPoint r t)
  have hT (r : Bool × Bool) : MapsTo (crossingChartSignedAxisPoint r) (Icc 0 δ) a.target := by
    intro t ht
    rw [P.target_eq]
    exact signedAxisPoint_mem_box hδR hδ r ht
  have hZero : (0 : Plane) ∈ a.target := P.center ▸ a.map_source P.mem_source
  have hZeroAt : a.symm 0 = x := by
    rw [← P.center]
    exact a.left_inv P.mem_source
  have hStart (r : Bool × Bool) : ray r 0 = x := by
    change a.symm (crossingChartSignedAxisPoint r 0) = x
    rw [signedAxisPoint_zero,hZeroAt]
  have hGraph (r : Bool × Bool) : MapsTo (ray r) (Ioo 0 δ) G := by
    intro t ht
    have htT := hT r (Ioo_subset_Icc_self ht)
    have hS : ray r t ∈ a.source := a.map_target htT
    apply (hCarrier _ hS).2 ((P.graph _ hS).2 ?_)
    change (a (a.symm _)).1 = 0 ∨ (a (a.symm _)).2 = 0
    rw [a.right_inv htT]
    rcases r with ⟨u,v⟩
    cases u <;> cases v <;> simp [crossingChartSignedAxisPoint,crossingChartAxisPoint]
  have hNe (r : Bool × Bool) (t : ℝ) (ht : t ∈ Ioc 0 δ) : ray r t ≠ x := by
    intro h
    exact signedAxisPoint_ne_origin r ht.1
      (a.symm.injOn (hT r (Ioc_subset_Icc_self ht)) hZero (h.trans hZeroAt.symm))
  have hDisjoint : Pairwise fun r s ↦ Disjoint (ray r '' Ioo 0 δ) (ray s '' Ioo 0 δ) := by
    intro r s hrs
    refine disjoint_left.mpr ?_
    rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,he⟩
    exact hrs (signedAxisPoint_label_eq_of_eq ht.1 hu.1
      (a.symm.injOn (hT r (Ioo_subset_Icc_self ht)) (hT s (Ioo_subset_Icc_self hu)) he.symm))
  let T := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
  have hTT : T ⊆ a.target := by
    rw [P.target_eq]
    have h : Ioo (-δ) δ ⊆ Ioo (-P.radius) P.radius :=
      Ioo_subset_Ioo (neg_le_neg hδR.le) hδR.le
    exact Set.prod_mono h h
  have hW : a.symm '' T ∈ nhds x := (a.isOpen_image_symm_of_subset_target
    (isOpen_Ioo.prod isOpen_Ioo) hTT).mem_nhds
    ⟨0,⟨⟨neg_lt_zero.mpr hδ,hδ⟩,⟨neg_lt_zero.mpr hδ,hδ⟩⟩,by
      rw [← P.center]
      exact a.left_inv P.mem_source⟩
  refine data.exists_materialRay_endpointEquiv hδ
    (fun r ↦ a.continuousOn_symm.comp (continuous_signedAxisPoint r).continuousOn (hT r))
    hStart hx hGraph hNe hDisjoint ?_
  filter_upwards [hW] with z hz hzG hzx
  obtain ⟨w,hw,rfl⟩ := hz
  have hAxes : w.1 = 0 ∨ w.2 = 0 := by
    have ha := hTT hw
    have h := (P.graph _ (a.map_target ha)).mp ((hCarrier _ (a.map_target ha)).mp hzG)
    rwa [a.right_inv ha] at h
  have hw0 : w ≠ 0 := by
    intro h
    exact hzx (by rw [h,← P.center]; exact a.left_inv P.mem_source)
  obtain ⟨r,t,ht,rfl⟩ := signedAxisPoint_exists_of_box_axis hw hw0 hAxes
  exact mem_iUnion.mpr ⟨r,t,ht,rfl⟩

end Crossing

end LeanGeometry.Ilmanen1995
