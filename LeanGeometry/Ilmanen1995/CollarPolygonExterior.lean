module

public import LeanGeometry.Ilmanen1995.PeriodicCollarSubdivision
public import LeanGeometry.Ilmanen1995.InscribedPolygonInsideComplex

import all LeanGeometry.Ilmanen1995.InscribedPolygonInsideComplex -- for the cyclic mesh convention
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
/-! # The exterior of an inner collar polygon -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology Schoenflies

local notation "Plane" => Schoenflies.Plane
local notation "S¹" => AddCircle (1 : ℝ)

/-- The part of the collar between two continuous graphs, with the
starting graph removed. The other graph is included. Either graph may
be the locally higher one. -/
@[expose] public def collarBetweenGraphsFrom
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) (a b : S¹ → ℝ) : Set Plane :=
  e.symm '' {z | z.2 ∈ uIcc (a z.1) (b z.1) \ {a z.1}}

private theorem graphPoint_mem_target
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) {R : ℝ}
    (hT : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target)
    {a b : S¹ → ℝ} (ha : ∀ θ, a θ ∈ Ioo (-R) R) (hb : ∀ θ, b θ ∈ Ioo (-R) R)
    {z : S¹ × ℝ} (hz : z.2 ∈ uIcc (a z.1) (b z.1)) : z ∈ e.target :=
  hT ⟨mem_univ _,(ordConnected_Ioo (a := -R) (b := R)).uIcc_subset (ha z.1) (hb z.1) hz⟩

/-- The actual intervening collar after removing the starting graph
is connected. The proof uses the continuous interpolation of the two
heights over the half-open unit interval. -/
public theorem isConnected_collarBetweenGraphsFrom
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) {R : ℝ}
    (hT : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target)
    (a b : S¹ → ℝ) (haC : Continuous a) (hbC : Continuous b)
    (ha : ∀ θ, a θ ∈ Ioo (-R) R) (hb : ∀ θ, b θ ∈ Ioo (-R) R)
    (hne : ∀ θ, a θ ≠ b θ) : IsConnected (collarBetweenGraphsFrom e a b) := by
  let J : Set (S¹ × ℝ) := univ ×ˢ Ioc (0 : ℝ) 1
  let F (z : S¹ × ℝ) := (z.1,a z.1 + (b z.1 - a z.1)*z.2)
  let D : Set (S¹ × ℝ) := {z | z.2 ∈ uIcc (a z.1) (b z.1) \ {a z.1}}
  have hContinuous : Continuous F := continuous_fst.prodMk
    ((haC.comp continuous_fst).add (((hbC.sub haC).comp continuous_fst).mul continuous_snd))
  have hJ : IsConnected J := isConnected_univ.prod (isConnected_Ioc zero_lt_one)
  have hF : F '' J = D := by
    apply subset_antisymm
    · rintro _ ⟨⟨θ,t⟩,ht,rfl⟩
      have ht' : t ∈ Ioc (0 : ℝ) 1 := ht.2
      have hl : a θ + (b θ - a θ)*t ≠ a θ := by
        intro he
        have h0 : (b θ - a θ)*t = 0 := by linarith
        have hne' := sub_ne_zero.mpr (hne θ).symm
        exact (mul_ne_zero hne' ht'.1.ne') h0
      refine ⟨?_,hl⟩
      change a θ + (b θ - a θ)*t ∈ uIcc (a θ) (b θ)
      rcases le_total (a θ) (b θ) with hle | hle
      · rw [uIcc_of_le hle]
        have hm := mul_le_mul_of_nonneg_left ht'.2 (sub_nonneg.mpr hle)
        exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hle) ht'.1.le),by linarith⟩
      · rw [uIcc_comm,uIcc_of_le hle]
        have hm := mul_le_mul_of_nonpos_left ht'.2 (sub_nonpos.mpr hle)
        exact ⟨by linarith,add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) ht'.1.le)⟩
    · rintro ⟨θ,s⟩ hs
      let t := (s-a θ)/(b θ-a θ)
      have hbar : s ∈ uIcc (a θ) (b θ) := hs.1
      have hsne : s ≠ a θ := hs.2
      have ht : t ∈ Ioc (0 : ℝ) 1 := by
        rcases lt_or_gt_of_ne (hne θ) with hlt | hgt
        · rw [uIcc_of_le hlt.le] at hbar
          exact ⟨div_pos (sub_pos.mpr (lt_of_le_of_ne hbar.1 hsne.symm)) (sub_pos.mpr hlt),
            (div_le_iff₀ (sub_pos.mpr hlt)).mpr (by linarith [hbar.2])⟩
        · rw [uIcc_comm,uIcc_of_le hgt.le] at hbar
          exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr (lt_of_le_of_ne hbar.2 hsne)) (sub_neg.mpr hgt),
            (div_le_iff_of_neg (sub_neg.mpr hgt)).mpr (by linarith [hbar.1])⟩
      refine ⟨(θ,t),⟨mem_univ _,ht⟩,Prod.ext rfl ?_⟩
      change a θ + (b θ-a θ)*((s-a θ)/(b θ-a θ)) = s
      rw [mul_comm (b θ-a θ),div_mul_cancel₀ _ (sub_ne_zero.mpr (hne θ).symm)]
      ring
  have hconn : IsConnected D := hF ▸ hJ.image _ hContinuous.continuousOn
  exact hconn.image _ (e.continuousOn_symm.mono (fun _ hz ↦ graphPoint_mem_target e hT ha hb hz.1))

private theorem collarBetweenGraphsFrom_disjoint_start
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) {R : ℝ}
    (hT : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target)
    (a b : S¹ → ℝ) (ha : ∀ θ, a θ ∈ Ioo (-R) R) (hb : ∀ θ, b θ ∈ Ioo (-R) R) :
    Disjoint (collarBetweenGraphsFrom e a b) (range (fun θ ↦ e.symm (θ,a θ))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,hz,rfl⟩ ⟨θ,he⟩
  have hzT := graphPoint_mem_target e hT ha hb hz.1
  have hθT : (θ,a θ) ∈ e.target := hT ⟨mem_univ _,ha θ⟩
  have h := e.symm.injOn hθT hzT he
  exact hz.2 (by rw [← h]; rfl)

/-- Removing the inner wall from the common closed collar annulus
leaves precisely the connected open-at-the-inner-end band. -/
public theorem collarGraphStrip_sdiff_inner_eq_between
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) {R : ℝ} (hR : 0 < R)
    (hT : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target)
    (g : S¹ → ℝ) (hg : ∀ θ, g θ ∈ Ioo (-R) 0) :
    collarGraphStrip e g \ range (fun θ ↦ e.symm (θ,g θ)) =
      collarBetweenGraphsFrom e g (fun _ ↦ 0) := by
  have hg' (θ : S¹) : g θ ∈ Ioo (-R) R := ⟨(hg θ).1,(hg θ).2.trans hR⟩
  have hz (θ : S¹) : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hR,hR⟩
  have hd := collarBetweenGraphsFrom_disjoint_start e hT g (fun _ ↦ 0) hg' hz
  apply subset_antisymm
  · rintro y ⟨⟨hy,hh⟩,hn⟩
    refine ⟨e y,⟨?_,?_⟩,e.left_inv hy⟩
    · change (e y).2 ∈ uIcc (g (e y).1) 0
      rw [uIcc_of_le (hg (e y).1).2.le]
      exact hh
    · intro h
      have he : (e y).2 = g (e y).1 := h
      apply hn
      refine ⟨(e y).1,?_⟩
      change e.symm ((e y).1,g (e y).1) = y
      rw [← he]
      exact e.left_inv hy
  · rintro _ hy
    refine ⟨?_,fun hp ↦ Set.disjoint_left.mp hd hy hp⟩
    obtain ⟨z, hz',rfl⟩ := hy
    have hZ := graphPoint_mem_target e hT hg' hz hz'.1
    have hI : z.2 ∈ Icc (g z.1) 0 := by
      simpa only [uIcc_of_le (hg z.1).2.le] using hz'.1
    change e.symm z ∈ e.source ∧ (e (e.symm z)).2 ∈ Icc (g (e (e.symm z)).1) 0
    rw [e.right_inv hZ]
    exact ⟨e.map_target hZ,hI⟩

/-- If one zero-section point is exterior to the inner polygon,
the whole annulus away from the polygon is exterior, and its exact
intersection with the polygon's closed bounded region is the polygon. -/
public theorem collarGraphStrip_inter_closed_inside_eq_inner
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) {R : ℝ} (hR : 0 < R)
    (hT : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target)
    (g : S¹ → ℝ) (hgC : Continuous g) (hg : ∀ θ, g θ ∈ Ioo (-R) 0)
    {P : Set Plane} (hP : P = range (fun θ ↦ e.symm (θ,g θ))) (hSep : IsSeparating P)
    (hOutside : ∃ θ : S¹, e.symm (θ,0) ∈ outside P) :
    collarGraphStrip e g ∩ closure (inside P) = P := by
  have hg' (θ : S¹) : g θ ∈ Ioo (-R) R := ⟨(hg θ).1,(hg θ).2.trans hR⟩
  have hz (θ : S¹) : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hR,hR⟩
  have hBand := collarGraphStrip_sdiff_inner_eq_between e hR hT g hg
  rw [← hP] at hBand
  have hConn : IsConnected (collarGraphStrip e g \ P) :=
    hBand.symm ▸ isConnected_collarBetweenGraphsFrom e hT g (fun _ ↦ 0) hgC continuous_const
      hg' hz (fun θ ↦ (hg θ).2.ne)
  have hCov : collarGraphStrip e g \ P ⊆ inside P ∪ outside P := by
    rw [inside_union_outside]
    exact sdiff_subset_compl _ _
  obtain ⟨θ,hθ⟩ := hOutside
  have hθB : e.symm (θ,0) ∈ collarGraphStrip e g \ P := by
    rw [hBand]
    exact ⟨(θ,0),⟨by rw [uIcc_of_le (hg θ).2.le]; exact ⟨(hg θ).2.le,le_rfl⟩,
      (hg θ).2.ne'⟩,rfl⟩
  have hOut : collarGraphStrip e g \ P ⊆ outside P :=
    hConn.isPreconnected.subset_right_of_subset_union hSep.isOpen_inside hSep.isOpen_outside
      disjoint_inside_outside hCov ⟨_,hθB,hθ⟩
  rw [(IsRegionOf.inside P).closure_eq hSep]
  refine subset_antisymm ?_ ?_
  · rintro y ⟨hy,hy'⟩
    rcases hy' with hyI | hyP
    · by_contra h
      exact Set.disjoint_left.mp disjoint_inside_outside hyI (hOut ⟨hy,h⟩)
    · exact hyP
  · intro y hy
    refine ⟨?_,Or.inr hy⟩
    obtain ⟨θ,rfl⟩ := hP ▸ hy
    have hθT : (θ,g θ) ∈ e.target := hT ⟨mem_univ _,hg' θ⟩
    change e.symm (θ,g θ) ∈ e.source ∧
      (e (e.symm (θ,g θ))).2 ∈ Icc (g (e (e.symm (θ,g θ))).1) 0
    rw [e.right_inv hθT]
    exact ⟨e.map_target hθT,le_rfl,(hg θ).2.le⟩

/-- A closed exterior component of an enclosing separating curve
lies entirely outside every separating curve contained in its inside.
The unboundedness of the enclosing exterior excludes the bounded
component of the nested curve. -/
public theorem closure_outside_subset_outside_of_nested
    {P Q : Set Plane} (hP : IsSeparating P) (hQ : IsSeparating Q) (hnest : P ⊆ inside Q) :
    closure (outside Q) ⊆ outside P := by
  have hClose := (IsRegionOf.outside Q).closure_eq hQ
  have hDisj : Disjoint (closure (outside Q)) P := by
    rw [Set.disjoint_left,hClose]
    intro z hz hzP
    rcases hz with hzO | hzQ
    · exact Set.disjoint_left.mp disjoint_inside_outside (hnest hzP) hzO
    · exact inside_subset_compl (hnest hzP) hzQ
  have hConn := hQ.isConnected_outside.closure
  obtain ⟨W,V,hWV,hsub⟩ := hP.exists_isRegionPair_subset hConn.isPreconnected hConn.nonempty hDisj
  rcases hWV with ⟨hwi,_⟩ | ⟨hwo,_⟩
  · exact (hQ.not_isBounded_outside
      (hP.isBounded_inside.subset (subset_closure.trans (hwi ▸ hsub)))).elim
  · exact hwo ▸ hsub

/-- The enclosing curve itself is outside the nested separating curve. -/
public theorem curve_subset_outside_of_subset_inside
    {P Q : Set Plane} (hP : IsSeparating P) (hQ : IsSeparating Q) (hnest : P ⊆ inside Q) :
    Q ⊆ outside P := by
  rw [← hQ.frontier_outside]
  exact frontier_subset_closure.trans (closure_outside_subset_outside_of_nested hP hQ hnest)

/-- Given separating height graphs on both sides of the zero section,
at least one entire polygonal wall has that zero section on its
unbounded side. The proof uses the actual half-open collar, so no
orientation or winding witness is needed. -/
public theorem zero_section_outside_one_of_two_collar_walls
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) {R : ℝ} (hR : 0 < R)
    (hT : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target)
    (a b : S¹ → ℝ) (haC : Continuous a) (hbC : Continuous b)
    (ha : ∀ θ, a θ ∈ Ioo (-R) 0) (hb : ∀ θ, b θ ∈ Ioo 0 R)
    {P Q : Set Plane}
    (hP : P = range (fun θ ↦ e.symm (θ,a θ))) (hQ : Q = range (fun θ ↦ e.symm (θ,b θ)))
    (hPsep : IsSeparating P) (hQsep : IsSeparating Q) :
    let Z := range (fun θ : S¹ ↦ e.symm (θ,0))
    Z ⊆ outside P ∨ Z ⊆ outside Q := by
  intro Z
  let D := collarBetweenGraphsFrom e a b
  let E := collarBetweenGraphsFrom e b a
  have ha' (θ : S¹) : a θ ∈ Ioo (-R) R := ⟨(ha θ).1,(ha θ).2.trans hR⟩
  have hb' (θ : S¹) : b θ ∈ Ioo (-R) R := ⟨(neg_lt_zero.mpr hR).trans (hb θ).1,(hb θ).2⟩
  have hlt (θ : S¹) : a θ < b θ := (ha θ).2.trans (hb θ).1
  have hDConn : IsConnected D := isConnected_collarBetweenGraphsFrom e hT a b haC hbC
    ha' hb' (fun θ ↦ (hlt θ).ne)
  have hEConn : IsConnected E := isConnected_collarBetweenGraphsFrom e hT b a hbC haC
    hb' ha' (fun θ ↦ (hlt θ).ne')
  have hDDisj : Disjoint D P := hP.symm ▸ collarBetweenGraphsFrom_disjoint_start e hT a b ha' hb'
  have hEDisj : Disjoint E Q := hQ.symm ▸ collarBetweenGraphsFrom_disjoint_start e hT b a hb' ha'
  have hZD : Z ⊆ D := by
    rintro _ ⟨θ,rfl⟩
    refine ⟨(θ,0),⟨?_,(ha θ).2.ne'⟩,rfl⟩
    change (0 : ℝ) ∈ uIcc (a θ) (b θ)
    rw [uIcc_of_le (hlt θ).le]
    exact ⟨(ha θ).2.le,(hb θ).1.le⟩
  have hZE : Z ⊆ E := by
    rintro _ ⟨θ,rfl⟩
    refine ⟨(θ,0),⟨?_,(hb θ).1.ne⟩,rfl⟩
    change (0 : ℝ) ∈ uIcc (b θ) (a θ)
    rw [uIcc_comm,uIcc_of_le (hlt θ).le]
    exact ⟨(ha θ).2.le,(hb θ).1.le⟩
  have hQD : Q ⊆ D := by
    rw [hQ]
    rintro _ ⟨θ,rfl⟩
    exact ⟨(θ,b θ),⟨right_mem_uIcc,(hlt θ).ne'⟩,rfl⟩
  have hPE : P ⊆ E := by
    rw [hP]
    rintro _ ⟨θ,rfl⟩
    exact ⟨(θ,a θ),⟨right_mem_uIcc,(hlt θ).ne⟩,rfl⟩
  obtain ⟨W,V,hWV,hDS⟩ := hPsep.exists_isRegionPair_subset hDConn.isPreconnected hDConn.nonempty hDDisj
  rcases hWV with ⟨hWI,_⟩ | ⟨hWO,_⟩
  · obtain ⟨U,T,hUT,hES⟩ := hQsep.exists_isRegionPair_subset hEConn.isPreconnected hEConn.nonempty hEDisj
    rcases hUT with ⟨hUI,_⟩ | ⟨hUO,_⟩
    · have hQin : Q ⊆ inside P := hQD.trans (hWI ▸ hDS)
      have hPin : P ⊆ inside Q := hPE.trans (hUI ▸ hES)
      have hPout : P ⊆ outside Q := curve_subset_outside_of_subset_inside hQsep hPsep hQin
      have hPnon : P.Nonempty := hP.symm ▸ range_nonempty _
      obtain ⟨z,hz⟩ := hPnon
      exact (Set.disjoint_left.mp disjoint_inside_outside (hPin hz) (hPout hz)).elim
    · exact Or.inr (hZE.trans (hUO ▸ hES))
  · exact Or.inl (hZD.trans (hWO ▸ hDS))

/-- Reverse the normal of a periodic collar while retaining its
material angular coordinate and its zero section. -/
@[expose] public def reversePeriodicCollarNormal
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) : OpenPartialHomeomorph Plane (S¹ × ℝ) :=
  e.transHomeomorph ((Homeomorph.refl S¹).prodCongr (Homeomorph.neg ℝ))

public theorem reversePeriodicCollarNormal_band
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) {R : ℝ}
    (hT : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target) :
    (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ (reversePeriodicCollarNormal e).target := by
  rintro ⟨θ,s⟩ hs
  change (θ,-s) ∈ e.target
  exact hT ⟨mem_univ _,by dsimp at hs ⊢; exact ⟨neg_lt_neg hs.2.2,by linarith [hs.2.1]⟩⟩

private theorem exists_inscribed_prepolygon_height_graph
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) {R h : ℝ} (hR : 0 < R)
    (hT : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target) (hh : h ∈ Ioo (-R) 0)
    (hAngular : ContDiffOn ℝ 1 (fun z : Plane ↦ (AddCircle.homeomorphCircle
      (show (1 : ℝ) ≠ 0 from one_ne_zero) (e z).1 : ℂ)) e.source)
    (hCurve : ContDiff ℝ 1 (fun t : ℝ ↦ e.symm ((t : S¹),h))) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ m : ℕ, N₀ ≤ m+3 →
      ∃ (P : PrePolygon m) (g : S¹ → ℝ),
        (∀ i : ZMod (m+3), P.vertex i = e.symm ((((i.val : ℝ)/((m+3 : ℕ) : ℝ) : ℝ) : S¹),h)) ∧
        Continuous g ∧ (∀ θ, g θ ∈ Ioo (-R) 0) ∧
        P.carrier = range (fun θ ↦ e.symm (θ,g θ)) := by
  obtain ⟨N₀,hN₀,hFine⟩ := exists_uniform_innerPolygon_annulus e hR hT hh hAngular hCurve
  refine ⟨N₀,hN₀,fun m hm ↦ ?_⟩
  let N := m+3
  have hN : 0 < N := by dsimp [N]; omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let γ (t : ℝ) := e.symm ((t : S¹),h)
  let node (j : ℕ) : ℝ := j / (N : ℝ)
  let v (i : Fin N) := γ (node i.val)
  have hTarget (t : ℝ) : ((t : S¹),h) ∈ e.target :=
    hT ⟨mem_univ _,hh.1,hh.2.trans hR⟩
  have hRead (t : ℝ) : (e (γ t)).1 = (t : S¹) := congrArg Prod.fst (e.right_inv (hTarget t))
  have hNode (i : Fin N) : node i.val ∈ Ico (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hNr.le,(div_lt_iff₀ hNr).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast i.isLt
  have hv : Injective v := by
    intro i j heq
    have h := congrArg (fun z ↦ (e z).1) heq
    change (e (γ (node i.val))).1 = (e (γ (node j.val))).1 at h
    rw [hRead,hRead] at h
    have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      (by simpa only [zero_add] using hNode i) (by simpa only [zero_add] using hNode j)).mp h
    have hc : (i.val : ℝ) = j.val := (div_left_inj₀ hNr.ne').mp he
    exact Fin.ext (by exact_mod_cast hc)
  have hEnd (i : Fin N) : γ (node (i.val+1)) = v (finiteBoundaryNext hN i) := by
    unfold finiteBoundaryNext
    split
    · rfl
    · rename_i hi
      have he : i.val+1=N := by have := i.isLt; omega
      rw [he,show node N = 1 from div_self hNr.ne']
      change γ 1 = γ (node 0)
      rw [show node 0 = 0 by simp [node]]
      change e.symm (((1 : ℝ) : S¹),h) = e.symm (((0 : ℝ) : S¹),h)
      rw [AddCircle.coe_period,AddCircle.coe_zero]
  obtain ⟨_,hMeet,g,hgC,hg,_,_,hInner,_,_⟩ := hFine N hm
  let F := ZMod.finEquiv N
  have hNext (i : ZMod N) : F.symm (i+1) = finiteBoundaryNext hN (F.symm i) := by
    rw [map_add,map_one,next_mesh_eq_fin_add_one]
  let P : PrePolygon m :=
    { vertex := v ∘ F.symm
      vertex_inj := hv.comp F.symm.injective
      edges_meet := fun i j hij ↦ by
        simp only [Function.comp_apply,hNext,← hEnd]
        exact (hMeet (F.symm i) (F.symm j) (F.symm.injective.ne hij)).le.trans inter_subset_left }
  have hPC : P.carrier = ⋃ i : Fin N, segment ℝ (γ (node i.val)) (γ (node (i.val+1))) := by
    ext z
    simp only [PrePolygon.carrier,PrePolygon.edge,P,Function.comp_apply,hNext,← hEnd,v,Set.mem_iUnion]
    refine ⟨fun ⟨i,hi⟩ ↦ ⟨F.symm i,hi⟩,fun ⟨i,hi⟩ ↦ ⟨F i,?_⟩⟩
    simpa only [F.symm_apply_apply] using hi
  refine ⟨P,g,fun i ↦ ?_,hgC,hg,hPC.trans ?_⟩
  · change e.symm (((node (F.symm i).val : ℝ) : S¹),h) = _
    rfl
  · simpa only [collarGraphInterpolation,sub_zero,one_mul] using hInner.symm

/-- Sufficiently fine genuine inscribed polygons on both sides select
a normal for which the exact annulus attaches to the bounded polygonal
region only along the polygon. No exterior-side hypothesis on the
given collar is required. -/
public theorem exists_oriented_inscribed_polygon_collar_attachment
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) {R h : ℝ} (hR : 0 < R)
    (hT : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target) (hh : h ∈ Ioo (-R) 0)
    (hAngular : ContDiffOn ℝ 1 (fun z : Plane ↦ (AddCircle.homeomorphCircle
      (show (1 : ℝ) ≠ 0 from one_ne_zero) (e z).1 : ℂ)) e.source)
    (hCurveNeg : ContDiff ℝ 1 (fun t : ℝ ↦ e.symm ((t : S¹),h)))
    (hCurvePos : ContDiff ℝ 1 (fun t : ℝ ↦ e.symm ((t : S¹),-h))) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ m : ℕ, N₀ ≤ m+3 →
      ∃ (d : OpenPartialHomeomorph Plane (S¹ × ℝ)) (P : PrePolygon m) (g : S¹ → ℝ),
        (d = e ∨ d = reversePeriodicCollarNormal e) ∧
        (∀ i : ZMod (m+3), P.vertex i = d.symm ((((i.val : ℝ)/((m+3 : ℕ) : ℝ) : ℝ) : S¹),h)) ∧
        Continuous g ∧ (∀ θ, g θ ∈ Ioo (-R) 0) ∧
        P.carrier = range (fun θ ↦ d.symm (θ,g θ)) ∧
        (∀ θ : S¹, d.symm (θ,0) ∈ outside P.carrier) ∧
        collarGraphStrip d g ∩ closure (inside P.carrier) = P.carrier := by
  let rev := reversePeriodicCollarNormal e
  have hTr := reversePeriodicCollarNormal_band e hT
  have hAngR : ContDiffOn ℝ 1 (fun z : Plane ↦ (AddCircle.homeomorphCircle
    (show (1 : ℝ) ≠ 0 from one_ne_zero) (rev z).1 : ℂ)) rev.source := hAngular
  have hCurveR : ContDiff ℝ 1 (fun t : ℝ ↦ rev.symm ((t : S¹),h)) := hCurvePos
  obtain ⟨N₀,hN₀,hFine⟩ := exists_inscribed_prepolygon_height_graph e hR hT hh hAngular hCurveNeg
  obtain ⟨N₁,_,hFineR⟩ := exists_inscribed_prepolygon_height_graph rev hR hTr hh hAngR hCurveR
  refine ⟨max N₀ N₁,hN₀.trans (le_max_left _ _),fun m hm ↦ ?_⟩
  obtain ⟨P,a,hPv,haC,ha,hP⟩ := hFine m ((le_max_left _ _).trans hm)
  obtain ⟨Q,c,hQv,hcC,hc,hQ⟩ := hFineR m ((le_max_right _ _).trans hm)
  let b (θ : S¹) := -c θ
  have hb (θ : S¹) : b θ ∈ Ioo 0 R :=
    ⟨neg_pos.mpr (hc θ).2,by dsimp [b]; linarith [(hc θ).1]⟩
  have hQ' : Q.carrier = range (fun θ ↦ e.symm (θ,b θ)) := hQ
  have hChoice := zero_section_outside_one_of_two_collar_walls e hR hT a b haC hcC.neg ha hb
    hP hQ' P.isSeparating_carrier Q.isSeparating_carrier
  rcases hChoice with hZ | hZ
  · have hZ' (θ : S¹) : e.symm (θ,0) ∈ outside P.carrier := hZ (mem_range_self θ)
    exact ⟨e,P,a,.inl rfl,hPv,haC,ha,hP,hZ',collarGraphStrip_inter_closed_inside_eq_inner
      e hR hT a haC ha hP P.isSeparating_carrier ⟨0,hZ' 0⟩⟩
  · have hZ' (θ : S¹) : rev.symm (θ,0) ∈ outside Q.carrier := by
      change e.symm (θ,-(0 : ℝ)) ∈ outside Q.carrier
      rw [neg_zero]
      exact hZ (mem_range_self θ)
    exact ⟨rev,Q,c,.inr rfl,hQv,hcC,hc,hQ,hZ',collarGraphStrip_inter_closed_inside_eq_inner
      rev hR hTr c hcC hc hQ Q.isSeparating_carrier ⟨0,hZ' 0⟩⟩

end LeanGeometry.Ilmanen1995
