module

public import LeanGeometry.Ilmanen1995.PeriodicCollarSubdivision
public import LeanGeometry.Ilmanen1995.PeriodicChordBandBranches
public import LeanGeometry.Ilmanen1995.MaterialSimplicialRealization
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Relative incidence of the actual periodic chord triangles -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Topology Geometry

local notation "Circle₁" => AddCircle (1 : ℝ)
local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => I ×ˢ I
local notation "Δ" => standardCoordinateTriangle

private theorem triangle_subset_closed_unit_square : Δ ⊆ Sq := by
  intro z hz
  exact ⟨hz.1,hz.2.1,hz.2.2.trans (sub_le_self _ hz.1.1)⟩

private theorem flip_triangle_subset_closed_unit_square (z : Plane) (hz : z ∈ Δ) :
    radialWedgeFlip z ∈ Sq := by
  have hS := triangle_subset_closed_unit_square hz
  exact ⟨⟨sub_nonneg.mpr hS.1.2,sub_le_self _ hS.1.1⟩,
    sub_nonneg.mpr hS.2.2,sub_le_self _ hS.2.1⟩

private theorem periodicChord_read_square
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (g : Circle₁ → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (p q : E)
    (hGraph : ∀ t ∈ I, (e (lineMap p q t)).2 = g (e (lineMap p q t)).1)
    {z : Plane} (hz : z ∈ Sq) :
    let θ := (e (lineMap p q z.1)).1
    let H := (1-z.2)*g θ
    (θ,H) ∈ e.target ∧
      e (periodicCollarChordBand e p q z) = (θ,H) := by
  intro θ H
  have hLo : g θ ≤ H := by
    have hS : 1-z.2 ≤ 1 := sub_le_self _ hz.2.1
    simpa only [one_mul,H] using mul_le_mul_of_nonpos_right hS (hNeg θ).2.le
  have hHi : H ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz.2.2) (hNeg θ).2.le
  have hT : (θ,H) ∈ e.target :=
    hTarget ⟨mem_univ _,(hNeg θ).1.trans_le hLo,hHi.trans_lt hR⟩
  refine ⟨hT,?_⟩
  change e (e.symm (θ,(1-z.2)*(e (lineMap p q z.1)).2)) = (θ,H)
  rw [hGraph z.1 hz.1]
  exact e.right_inv hT

private theorem periodicChord_zero_of_mem_innerWall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (g : Circle₁ → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (p q : E)
    (hGraph : ∀ t ∈ I, (e (lineMap p q t)).2 = g (e (lineMap p q t)).1)
    {z : Plane} (hz : z ∈ Sq)
    (hx : periodicCollarChordBand e p q z ∈ range (fun θ ↦ e.symm (θ,g θ))) :
    z.2 = 0 := by
  let θ := (e (lineMap p q z.1)).1
  obtain ⟨θ',hθ'⟩ := hx
  have hTarget' : (θ',g θ') ∈ e.target :=
    hTarget ⟨mem_univ _,(hNeg θ').1,(hNeg θ').2.trans hR⟩
  have hRead := (periodicChord_read_square e g hR hTarget hNeg p q hGraph hz).2
  have hRead' := e.right_inv hTarget'
  change e.symm (θ',g θ') = periodicCollarChordBand e p q z at hθ'
  rw [hθ',hRead] at hRead'
  have hθ : θ' = θ := (congrArg (Prod.fst : Circle₁ × ℝ → Circle₁) hRead').symm
  have hh := congrArg (Prod.snd : Circle₁ × ℝ → ℝ) hRead'
  change (1-z.2)*g θ = g θ' at hh
  rw [hθ] at hh
  have hEq : 1-z.2 = 1 := mul_right_cancel₀ (hNeg θ).2.ne (hh.trans (one_mul _).symm)
  linarith

private theorem periodicChord_inner_edge_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (p q : E) (t : ℝ)
    (ht : lineMap p q t ∈ e.source) :
    periodicCollarChordBand e p q (t,0) = lineMap p q t := by
  simpa [periodicCollarChordBand] using e.left_inv ht

/-- One of the two periodic triangles meets the actual inner boundary
in the entire original refined chord. The rotated triangle meets it
at exactly the chord's terminal vertex. -/
public theorem periodicChordTriangles_inter_innerWall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (g : Circle₁ → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (p q : E)
    (hSource : MapsTo (lineMap p q) I e.source)
    (hGraph : ∀ t ∈ I, (e (lineMap p q t)).2 = g (e (lineMap p q t)).1) :
    let P := periodicCollarChordBand e p q
    let Q := P ∘ radialWedgeFlip
    let B := range (fun θ ↦ e.symm (θ,g θ))
    P '' Δ ∩ B = segment ℝ p q ∧ Q '' Δ ∩ B = {q} := by
  intro P Q B
  have hB (t : ℝ) (ht : t ∈ I) : lineMap p q t ∈ B := by
    refine ⟨(e (lineMap p q t)).1,?_⟩
    change e.symm ((e (lineMap p q t)).1,g (e (lineMap p q t)).1) = _
    rw [← hGraph t ht]
    exact e.left_inv (hSource ht)
  have hPi (t : ℝ) (ht : t ∈ I) : P (t,0) = lineMap p q t :=
    periodicChord_inner_edge_apply e p q t (hSource ht)
  have h₁ : (1 : ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
  constructor
  · ext y
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hy⟩
      have hS := triangle_subset_closed_unit_square hz
      have h0 := periodicChord_zero_of_mem_innerWall e g hR hTarget hNeg p q hGraph hS hy
      have hZ : z = (z.1,0) := Prod.ext rfl h0
      rw [hZ,hPi _ hS.1]
      exact lineMap_mem_segment ℝ p q hS.1
    · intro hy
      obtain ⟨t,ht,rfl⟩ := (segment_eq_image_lineMap ℝ p q).subset hy
      exact ⟨⟨(t,0),⟨ht,le_rfl,sub_nonneg.mpr ht.2⟩,
        hPi t ht⟩,hB t ht⟩
  · ext y
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hy⟩
      have hS := flip_triangle_subset_closed_unit_square z hz
      have h0 := periodicChord_zero_of_mem_innerWall e g hR hTarget hNeg p q hGraph hS hy
      change 1-z.2 = 0 at h0
      have hz₂ : z.2 = 1 := by linarith
      have hz₁ : z.1 = 0 := by linarith [hz.1.1,hz.2.2]
      have hFlip : radialWedgeFlip z = (1,0) := by simp [radialWedgeFlip,hz₁,hz₂]
      change P (radialWedgeFlip z) ∈ ({q} : Set E)
      rw [hFlip,hPi 1 h₁,lineMap_apply_one]
      exact mem_singleton q
    · intro hy
      have he : y = q := hy
      subst y
      have hD : ((0,1) : Plane) ∈ Δ := by
        change ((0 : ℝ) ∈ Icc 0 1) ∧ ((1 : ℝ) ∈ Icc 0 (1-0))
        norm_num
      refine ⟨⟨(0,1),hD,?_⟩,by simpa only [lineMap_apply_one] using hB 1 h₁⟩
      change P (radialWedgeFlip (0,1)) = q
      have hFlip : radialWedgeFlip (0,1) = (1,0) := by simp [radialWedgeFlip]
      rw [hFlip,hPi 1 h₁,lineMap_apply_one]

private theorem periodicChordTriangles_subset_strip
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (g : Circle₁ → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (p q : E)
    (hGraph : ∀ t ∈ I, (e (lineMap p q t)).2 = g (e (lineMap p q t)).1) :
    let P := periodicCollarChordBand e p q
    P '' Δ ⊆ collarGraphStrip e g ∧ (P ∘ radialWedgeFlip) '' Δ ⊆ collarGraphStrip e g := by
  intro P
  have hIm : P '' Sq ⊆ collarGraphStrip e g := by
    have hEq : P '' Sq = collarGraphStripOver e g ((Prod.fst ∘ e) '' segment ℝ p q) :=
      periodic_collar_chord_interpolation_image_eq_stripOver e g hR hTarget hNeg p q hGraph
    rw [hEq]
    exact Set.inter_subset_left
  refine ⟨(image_mono triangle_subset_closed_unit_square).trans hIm,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact hIm (mem_image_of_mem _ (flip_triangle_subset_closed_unit_square z hz))

/-- Once the actual inner-wall intersection of the triangulated core
and the collar is known, each collar triangle meets each core simplex
in precisely the convex hull of its common material vertices. -/
public theorem periodicChordTriangles_inter_coreSimplex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (g : Circle₁ → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (p q : E)
    (hSource : MapsTo (lineMap p q) I e.source)
    (hGraph : ∀ t ∈ I, (e (lineMap p q t)).2 = g (e (lineMap p q t)).1)
    [DecidableEq E] (K : SimplicialComplex ℝ E) (he : ({p,q} : Finset E) ∈ K.faces)
    (hCore : K.space ∩ collarGraphStrip e g = range (fun θ ↦ e.symm (θ,g θ))) :
    let P := periodicCollarChordBand e p q
    let Q := P ∘ radialWedgeFlip
    ∀ s ∈ K.faces,
      P '' Δ ∩ convexHull ℝ (s : Set E) =
        convexHull ℝ ((({p,q} : Finset E) ∩ s : Finset E) : Set E) ∧
      Q '' Δ ∩ convexHull ℝ (s : Set E) =
        convexHull ℝ ((({q} : Finset E) ∩ s : Finset E) : Set E) := by
  intro P Q s hs
  have hWall := periodicChordTriangles_inter_innerWall e g hR hTarget hNeg p q hSource hGraph
  have hStrip := periodicChordTriangles_subset_strip e g hR hTarget hNeg p q hGraph
  have hSub := K.convexHull_subset_space hs
  let B := range (fun θ ↦ e.symm (θ,g θ))
  have hInter (U : Set E) (hU : U ⊆ collarGraphStrip e g) :
      U ∩ convexHull ℝ (s : Set E) = (U∩B) ∩ convexHull ℝ (s : Set E) := by
    ext x
    constructor
    · rintro ⟨hx,hxs⟩
      have hxB : x ∈ B := by
        change x ∈ range (fun θ ↦ e.symm (θ,g θ))
        rw [← hCore]
        exact ⟨hSub hxs,hU hx⟩
      exact ⟨⟨hx,hxB⟩,hxs⟩
    · exact fun h ↦ ⟨h.1.1,h.2⟩
  have hq : ({q} : Finset E) ∈ K.faces :=
    K.down_closed he (by simp) (Finset.singleton_nonempty q)
  constructor
  · have hE : convexHull ℝ (({p,q} : Finset E) : Set E) = segment ℝ p q := by
      simp [convexHull_pair]
    rw [hInter _ hStrip.1,hWall.1,← hE]
    simpa only [Finset.coe_inter] using
      K.convexHull_inter_convexHull he hs
  · have hE : convexHull ℝ (({q} : Finset E) : Set E) = {q} := by simp
    rw [hInter _ hStrip.2,hWall.2,← hE]
    simpa only [Finset.coe_inter] using K.convexHull_inter_convexHull hq hs


/-- The attached collar has the concrete product model consisting
of the core at height zero and its actual inner wall times the
closed unit interval. The two descriptions agree on their shared
seam, and the glued homeomorphism keeps the original material
coordinates on both pieces. -/
public theorem exists_homeomorph_periodicCollar_attached_core
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (g : Circle₁ → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (hG : Continuous g)
    (D : Set E) (hD : IsCompact D)
    (hCore : D ∩ collarGraphStrip e g = range (fun θ ↦ e.symm (θ,g θ))) :
    let B := range (fun θ ↦ e.symm (θ,g θ))
    let C := collarGraphStrip e g
    let Z := D ×ˢ ({0} : Set ℝ) ∪ B ×ˢ I
    ∃ F : Z ≃ₜ ↥(D ∪ C),
      (∀ x (hx : x ∈ D), (F ⟨(x,0),Or.inl ⟨hx,rfl⟩⟩).val = x) ∧
      ∀ z (hz : z ∈ B ×ˢ I), (F ⟨z,Or.inr hz⟩).val =
        e.symm ((e z.1).1,(1-z.2)*g (e z.1).1) := by
  intro B C Z
  have hBand (θ : Circle₁) : (θ,g θ) ∈ e.target :=
    hTarget ⟨mem_univ _,(hNeg θ).1,(hNeg θ).2.trans hR⟩
  let wall (θ : Circle₁) := e.symm (θ,g θ)
  have hWall (x : E) (hx : x ∈ B) : x ∈ e.source ∧ (e x).2 = g (e x).1 := by
    obtain ⟨θ,rfl⟩ := hx
    have hRead := e.right_inv (hBand θ)
    change e.symm (θ,g θ) ∈ e.source ∧ _
    rw [hRead]
    exact ⟨e.map_target (hBand θ),rfl⟩
  have hBase (x : E) (hx : x ∈ B) : e.symm ((e x).1,g (e x).1) = x := by
    rw [← (hWall x hx).2]
    exact e.left_inv (hWall x hx).1
  have hCompactB : IsCompact B := by
    let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    have hW : Continuous wall :=
      e.continuousOn_symm.comp_continuous (continuous_id.prodMk hG) hBand
    exact isCompact_range hW
  have hBC : B ⊆ D := fun x hx ↦ (show x ∈ D ∩ C from hCore.symm ▸ hx).1
  let B₁ := B ×ˢ I
  let D₀ := D ×ˢ ({0} : Set ℝ)
  let β (z : B₁) : Circle₁ × I := ((e z.val.1).1,⟨z.val.2,z.property.2⟩)
  let J := collarGraphInterpolation e g
  obtain ⟨hJ,hJC,_⟩ := collarGraphInterpolation_embedding e hR hTarget hG hNeg
  have hβC : Continuous β := by
    have hF : Continuous (fun z : B₁ ↦ e z.val.1) :=
      e.continuousOn.comp_continuous (continuous_fst.comp continuous_subtype_val)
        (fun z ↦ (hWall z.val.1 z.property.1).1)
    exact (continuous_fst.comp hF).prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  have hβI : Injective β := by
    intro z w hz
    have h₁ := congrArg (Prod.fst : Circle₁ × I → Circle₁) hz
    have h₂ := congrArg (fun v : Circle₁ × I ↦ v.2.val) hz
    apply Subtype.ext
    apply Prod.ext ?_ h₂
    show z.val.1 = w.val.1
    rw [← hBase z.val.1 z.property.1,← hBase w.val.1 w.property.1]
    rw [show (e z.val.1).1 = (e w.val.1).1 from h₁]
  have hβS : Surjective β := by
    rintro ⟨θ,t⟩
    refine ⟨⟨(wall θ,t.val),⟨⟨θ,rfl⟩,t.property⟩⟩,?_⟩
    refine Prod.ext ?_ ?_
    · have hRead := congrArg (Prod.fst : Circle₁ × ℝ → Circle₁) (e.right_inv (hBand θ))
      exact hRead
    · exact Subtype.ext rfl
  let s : Bool → Set (E × ℝ)
    | false => D₀
    | true => B₁
  let f : ∀ i, s i → E
    | false => fun z ↦ z.val.1
    | true => J ∘ β
  have hs : ∀ i, IsCompact (s i)
    | false => hD.prod isCompact_singleton
    | true => hCompactB.prod isCompact_Icc
  have hfC : ∀ i, Continuous (f i)
    | false => continuous_fst.comp continuous_subtype_val
    | true => hJ.continuous.comp hβC
  have hfI : ∀ i, Injective (f i)
    | false => fun z w h ↦ Subtype.ext (Prod.ext h (z.property.2.trans w.property.2.symm))
    | true => hJ.injective.comp hβI
  have hRet (z : B₁) (hz : z.val.2 = 0) : f true z = z.val.1 := by
    change e.symm ((e z.val.1).1,(1-z.val.2)*g (e z.val.1).1) = z.val.1
    rw [hz,sub_zero,one_mul,hBase z.val.1 z.property.1]
  have hfD : range (f false) = D := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact z.property.1
    · intro hx
      exact ⟨⟨(x,0),⟨hx,rfl⟩⟩,rfl⟩
  have hfB : range (f true) = C := by
    change range (J ∘ β) = C
    rw [range_comp,hβS.range_eq,image_univ,hJC]
  have hAgree : ∀ i j x (hx : x ∈ s i) (hy : x ∈ s j), f i ⟨x,hx⟩ = f j ⟨x,hy⟩ := by
    intro i j x hx hy
    cases i <;> cases j
    · rfl
    · exact (hRet ⟨x,hy⟩ hx.2).symm
    · exact hRet ⟨x,hx⟩ hy.2
    · rfl
  have hSelf (i : Bool) : {z : s i | z.val ∈ s i} = univ :=
    eq_univ_of_forall (fun z ↦ z.property)
  have hMeet : ∀ i j, range (f i) ∩ range (f j) = f i '' {z | z.val ∈ s j} := by
    intro i j
    cases i <;> cases j
    · rw [hSelf false,image_univ,inter_self]
    · rw [hfD,hfB,hCore]
      ext x
      constructor
      · intro hx
        exact ⟨⟨(x,0),⟨hBC hx,rfl⟩⟩,⟨hx,left_mem_Icc.mpr zero_le_one⟩,rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact hz.1
    · rw [hfD,hfB,inter_comm,hCore]
      ext x
      constructor
      · intro hx
        let z : B₁ := ⟨(x,0),⟨hx,left_mem_Icc.mpr zero_le_one⟩⟩
        exact ⟨z,⟨hBC hx,rfl⟩,hRet z rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact hRet z hz.2 ▸ z.property.1
    · rw [hSelf true,image_univ,inter_self]
  obtain ⟨H,hH⟩ := exists_homeomorph_iUnion_of_compact_pieces s hs f hfC hfI hAgree hMeet
  have hZ : (⋃ i, s i) = Z := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨b,hb⟩
      cases b
      · exact Or.inl hb
      · exact Or.inr hb
    · rintro (ha | hb)
      · exact ⟨false,ha⟩
      · exact ⟨true,hb⟩
  have hU : (⋃ i, range (f i)) = D ∪ C := by
    ext x
    simp only [mem_iUnion,mem_union]
    constructor
    · rintro ⟨b,hb⟩
      cases b
      · exact Or.inl (hfD ▸ hb)
      · exact Or.inr (hfB ▸ hb)
    · rintro (ha | hb)
      · exact ⟨false,hfD.symm ▸ ha⟩
      · exact ⟨true,hfB.symm ▸ hb⟩
  let F := (Homeomorph.setCongr hZ.symm).trans (H.trans (Homeomorph.setCongr hU))
  refine ⟨F,?_,?_⟩
  · intro x hx
    exact hH false ⟨(x,0),⟨hx,rfl⟩⟩
  · intro z hz
    exact hH true ⟨z,hz⟩


/-- The periodic angular projection is injective on a transverse
refined chord contained in one real branch. -/
public theorem injective_periodicChord_angle_of_lift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (a : ℝ) (p q : E)
    (hSource : MapsTo (lineMap p q) I (realPeriodicCollar e a).source)
    (hDeriv : ∀ t ∈ I, 0 < deriv (fun u ↦ (realPeriodicCollar e a (lineMap p q u)).1) t) :
    InjOn (fun t ↦ (e (lineMap p q t)).1) I := by
  let d := realPeriodicCollar e a
  let F (t : ℝ) := (d (lineMap p q t)).1
  have hF : StrictMonoOn F I :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht ↦ (differentiableAt_of_deriv_ne_zero (hDeriv t ht).ne').continuousAt.continuousWithinAt)
      (fun t ht ↦ hDeriv t (interior_subset ht))
  let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  intro s hs t ht he
  have hs' : F s ∈ Ico a (a+1) :=
    Ioo_subset_Ico_self (realPeriodicCollar_longitudinal_mem e a (hSource hs))
  have ht' : F t ∈ Ico a (a+1) :=
    Ioo_subset_Ico_self (realPeriodicCollar_longitudinal_mem e a (hSource ht))
  have hA (u : ℝ) (hu : u ∈ I) : ((F u : ℝ) : Circle₁) = (e (lineMap p q u)).1 :=
    congrArg (Prod.fst : Circle₁ × ℝ → Circle₁) (realPeriodicCollar_read e a (hSource hu))
  exact hF.injOn hs ht ((AddCircle.coe_eq_coe_iff_of_mem_Ico hs' ht').mp
    ((hA s hs).trans (he.trans (hA t ht).symm)))

/-- The material inward normal segment at one periodic angle. -/
@[expose] public def periodicCollarNormalFiber
    {E : Type*} [TopologicalSpace E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (g : Circle₁ → ℝ) (θ : Circle₁) : Set E :=
  e.symm '' ({θ} ×ˢ Icc (g θ) 0)

private theorem periodicChord_triangle_normal_slice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (g : Circle₁ → ℝ)
    {R : ℝ} (_hR : 0 < R)
    (_hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (p q : E)
    (hGraph : ∀ t ∈ I, (e (lineMap p q t)).2 = g (e (lineMap p q t)).1)
    {t : ℝ} (ht : t ∈ I) :
    (fun u : ℝ ↦ periodicCollarChordBand e p q (t,u)) '' I =
      periodicCollarNormalFiber e g (e (lineMap p q t)).1 := by
  let θ := (e (lineMap p q t)).1
  ext y
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hlo : g θ ≤ (1-u)*g θ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonpos_right (sub_le_self (1 : ℝ) hu.1) (hNeg θ).2.le
    have hhi : (1-u)*g θ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.2) (hNeg θ).2.le
    refine ⟨(θ,(1-u)*g θ),⟨rfl,hlo,hhi⟩,?_⟩
    change e.symm (θ,(1-u)*g θ) = e.symm (θ,(1-u)*(e (lineMap p q t)).2)
    rw [hGraph _ ht]
  · rintro ⟨z,hz,rfl⟩
    have hθ : z.1 = θ := hz.1
    have hv : z.2 ∈ Icc (g θ) 0 := hz.2
    have hRatio : z.2 / g θ ∈ I := ⟨
      (le_div_iff_of_neg (hNeg θ).2).mpr (by simpa only [zero_mul] using hv.2),
      (div_le_iff_of_neg (hNeg θ).2).mpr (by simpa only [one_mul] using hv.1)⟩
    let s := 1-z.2/g θ
    refine ⟨s,⟨sub_nonneg.mpr hRatio.2,sub_le_self _ hRatio.1⟩,?_⟩
    change e.symm (θ,(1-s)*(e (lineMap p q t)).2) = e.symm z
    apply congrArg e.symm
    refine Prod.ext hθ.symm ?_
    rw [hGraph _ ht]
    change (1-(1-z.2/g θ))*g θ = z.2
    rw [sub_sub_cancel,div_mul_cancel₀ _ (hNeg θ).2.ne]

private theorem periodicChord_parameter_of_mem_endFiber
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (g : Circle₁ → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (p q : E)
    (hGraph : ∀ t ∈ I, (e (lineMap p q t)).2 = g (e (lineMap p q t)).1)
    (hInj : InjOn (fun t ↦ (e (lineMap p q t)).1) I)
    {z : Plane} (hz : z ∈ Sq) {t : ℝ} (ht : t ∈ I)
    (hy : periodicCollarChordBand e p q z ∈ periodicCollarNormalFiber e g (e (lineMap p q t)).1) :
    z.1 = t := by
  obtain ⟨v,hv,hY⟩ := hy
  let θ := (e (lineMap p q t)).1
  have hv₁ : v.1 = θ := hv.1
  have hvT : v ∈ e.target :=
    hTarget ⟨mem_univ _,(hNeg θ).1.trans_le hv.2.1,hv.2.2.trans_lt hR⟩
  have hImage := (periodicChord_read_square e g hR hTarget hNeg p q hGraph hz).2
  have hRead : e (periodicCollarChordBand e p q z) = v :=
    hY ▸ e.right_inv hvT
  have he := congrArg (Prod.fst : Circle₁ × ℝ → Circle₁) (hImage.symm.trans hRead)
  exact hInj hz.1 ht (he.trans hv₁)

/-- The exact normal-fiber incidences of the two periodic triangles.
At each endpoint one triangle contributes the entire normal edge,
and its partner contributes only the corresponding corner vertex. -/
public theorem periodicChordTriangles_inter_endFibers
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (g : Circle₁ → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (p q : E)
    (hSource : MapsTo (lineMap p q) I e.source)
    (hGraph : ∀ t ∈ I, (e (lineMap p q t)).2 = g (e (lineMap p q t)).1)
    (hInj : InjOn (fun t ↦ (e (lineMap p q t)).1) I) :
    let P := periodicCollarChordBand e p q
    let Q := P ∘ radialWedgeFlip
    let L := periodicCollarNormalFiber e g (e p).1
    let R := periodicCollarNormalFiber e g (e q).1
    P '' Δ ∩ L = L ∧ Q '' Δ ∩ L = {e.symm ((e p).1,0)} ∧
      P '' Δ ∩ R = {q} ∧ Q '' Δ ∩ R = R := by
  intro P Q L RR
  have h0 : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
  have hL : (fun u : ℝ ↦ P (0,u)) '' I = L := by
    simpa only [lineMap_apply_zero] using periodicChord_triangle_normal_slice
      (e := e) g hR hTarget hNeg p q hGraph h0
  have hR' : (fun u : ℝ ↦ P (1,u)) '' I = RR := by
    simpa only [lineMap_apply_one] using periodicChord_triangle_normal_slice
      (e := e) g hR hTarget hNeg p q hGraph h1
  have hPar (z : Plane) (hz : z ∈ Sq) (t : ℝ) (ht : t ∈ I)
      (hy : P z ∈ periodicCollarNormalFiber e g (e (lineMap p q t)).1) : z.1 = t :=
    periodicChord_parameter_of_mem_endFiber e g hR hTarget hNeg p q hGraph hInj hz ht hy
  have hTop : P (0,1) = e.symm ((e p).1,0) := by
    change periodicCollarChordBand e p q (0,1) = _
    simp [periodicCollarChordBand]
  have hBottom : P (1,0) = q := by
    change periodicCollarChordBand e p q (1,0) = _
    simpa only [lineMap_apply_one] using periodicChord_inner_edge_apply e p q 1 (hSource h1)
  have hA : ((1,0) : Plane) ∈ Δ := by
    change ((1 : ℝ) ∈ I) ∧ ((0 : ℝ) ∈ Icc 0 (1-1))
    norm_num
  refine ⟨?_,?_,?_,?_⟩
  · refine Set.Subset.antisymm inter_subset_right (fun y hy ↦ ⟨?_,hy⟩)
    rw [← hL] at hy
    obtain ⟨u,hu,rfl⟩ := hy
    exact ⟨(0,u),⟨h0,by simpa only [sub_zero] using hu⟩,rfl⟩
  · ext y
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hy⟩
      have hp := hPar (radialWedgeFlip z) (flip_triangle_subset_closed_unit_square z hz) 0 h0
        (by
          change P (radialWedgeFlip z) ∈ L at hy
          simpa only [lineMap_apply_zero] using hy)
      change 1-z.1 = 0 at hp
      have hz₁ : z.1 = 1 := by linarith
      have hz₂ : z.2 = 0 := by linarith [hz.2.1,hz.2.2]
      have hFlip : radialWedgeFlip z = (0,1) := by simp [radialWedgeFlip,hz₁,hz₂]
      change P (radialWedgeFlip z) ∈ _
      rw [hFlip,hTop]
      exact mem_singleton _
    · intro hy
      have h : y = e.symm ((e p).1,0) := hy
      subst y
      have hFlip : radialWedgeFlip (1,0) = (0,1) := by simp [radialWedgeFlip]
      refine ⟨⟨(1,0),hA,?_⟩,?_⟩
      · change P (radialWedgeFlip (1,0)) = _
        rw [hFlip,hTop]
      · rw [← hL,← hTop]
        exact mem_image_of_mem _ h1
  · ext y
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hy⟩
      have hz₁ := hPar z (triangle_subset_closed_unit_square hz) 1 h1
        (by simpa only [lineMap_apply_one] using hy)
      have hz₂ : z.2 = 0 := by linarith [hz.2.1,hz.2.2]
      rw [show z = (1,0) from Prod.ext hz₁ hz₂,hBottom]
      exact mem_singleton _
    · intro hy
      have h : y = q := hy
      subst y
      exact ⟨⟨(1,0),hA,hBottom⟩,hBottom ▸ hR' ▸ mem_image_of_mem _ h0⟩
  · refine Set.Subset.antisymm inter_subset_right (fun y hy ↦ ⟨?_,hy⟩)
    rw [← hR'] at hy
    obtain ⟨u,hu,rfl⟩ := hy
    have hD : ((0,1-u) : Plane) ∈ Δ := ⟨h0,sub_nonneg.mpr hu.2,by simpa only [sub_zero] using (sub_le_self (1 : ℝ) hu.1)⟩
    refine ⟨(0,1-u),hD,?_⟩
    change P (radialWedgeFlip (0,1-u)) = P (1,u)
    have hFlip : radialWedgeFlip (0,1-u) = (1,u) := by simp [radialWedgeFlip]
    rw [hFlip]

end LeanGeometry.Ilmanen1995
