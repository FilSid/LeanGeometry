module

public import LeanGeometry.Ilmanen1995.ThinCollarEmbedding
public import LeanGeometry.Ilmanen1995.CutOpenCollarMaterialFace

/-! # A uniform positive-depth collar from local product readouts -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology
open scoped unitInterval

variable {B X : Type*} [TopologicalSpace B] [CompactSpace B]
  [TopologicalSpace X] [T2Space X]

/-- Every open neighborhood of a compact zero section contains a single
closed strip of positive uniform thickness. -/
public theorem exists_uniform_closed_strip_subset
    {W : Set (B × I)} (hW : IsOpen W) (hZero : ∀ b : B, (b,0) ∈ W) :
    ∃ a : I, 0 < a ∧ a < 1 ∧ ((univ : Set B) ×ˢ Iic a) ⊆ W := by
  let bad := Prod.snd '' Wᶜ
  have hBad : IsClosed bad := (hW.isClosed_compl.isCompact.image continuous_snd).isClosed
  have h0 : (0 : I) ∉ bad := by
    rintro ⟨⟨b,t⟩,ht,he⟩
    change t = 0 at he
    subst t
    exact ht (hZero b)
  obtain ⟨r,hr,hSmall⟩ := Metric.mem_nhds_iff.mp (hBad.isOpen_compl.mem_nhds h0)
  let d := min r 1 / 2
  have hm : 0 < min r 1 := lt_min hr zero_lt_one
  have hd : 0 < d := half_pos hm
  have hdR : d < r := (half_lt_self hm).trans_le (min_le_left _ _)
  have hd1 : d < 1 := (half_lt_self hm).trans_le (min_le_right _ _)
  let a : I := ⟨d,hd.le,hd1.le⟩
  refine ⟨a,hd,hd1,?_⟩
  rintro ⟨b,t⟩ ⟨_,ht⟩
  by_contra hn
  have hBall : t ∈ Metric.ball (0 : I) r := by
    change dist t.val (0 : ℝ) < r
    rw [Real.dist_0_eq_abs,abs_of_nonneg t.property.1]
    exact lt_of_le_of_lt ht hdR
  exact hSmall hBall ⟨(b,t),hn,rfl⟩

/-- Scaling the true collar height, keeping the original zero section. -/
@[expose] public def inwardDepth (a t : I) : I :=
  ⟨a.val*t.val,mul_nonneg a.property.1 t.property.1,
    (mul_le_of_le_one_right a.property.1 t.property.2).trans a.property.2⟩

@[simp] public theorem inwardDepth_zero (a : I) : inwardDepth a 0 = 0 :=
  Subtype.ext (mul_zero a.val)

@[simp] public theorem inwardDepth_one (a : I) : inwardDepth a 1 = a :=
  Subtype.ext (mul_one a.val)

private theorem inwardDepth_continuous (a : I) : Continuous (inwardDepth a) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

private theorem inwardDepth_injective {a : I} (ha : 0 < a) : Injective (inwardDepth a) :=
  fun _ _ h ↦ Subtype.ext (mul_left_cancel₀ (show (0 : ℝ) < a.val from ha).ne' (congrArg Subtype.val h))

private theorem inwardDepth_mem_Iic (a t : I) : inwardDepth a t ∈ Iic a :=
  mul_le_of_le_one_right a.property.1 t.property.2

private theorem inwardDepth_image_Iio {a : I} (ha : 0 < a) :
    inwardDepth a '' Iio (1 : I) = Iio a := by
  ext t
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact mul_lt_of_lt_one_right ha hu
  · intro ht
    have hq := (div_lt_one₀ ha).mpr ht
    let u : I := ⟨t.val/a.val,div_nonneg t.property.1 ha.le,hq.le⟩
    refine ⟨u,hq,Subtype.ext ?_⟩
    change a.val*(t.val/a.val) = t.val
    rw [mul_comm,div_mul_cancel₀ _ (show (0 : ℝ) < a.val from ha).ne']

/-- Local actual products for one material track globalize to one
closed embedded collar of positive uniform depth, with open collar
core and the literal original phase on its zero section. -/
public theorem exists_global_inward_collar_of_local_products
    (track : B × I → X) (hTrack : Continuous track)
    (hZero : Injective (fun b ↦ track (b,0)))
    (hLocal : ∀ b, ∃ W : Set (B × I), IsOpen W ∧ (b,0) ∈ W ∧
      IsOpenEmbedding (fun z : W ↦ track z.val)) :
    ∃ a : I, 0 < a ∧ a < 1 ∧
      ∃ c : B × I → X,
        IsClosedEmbedding c ∧
        IsOpen (c '' ((univ : Set B) ×ˢ Iio (1 : I))) ∧
        ∀ b t, c (b,t) = track (b,inwardDepth a t) := by
  classical
  choose W hW hWB hOpen using hLocal
  obtain ⟨a,ha,ha₁,hInj⟩ := exists_thin_strip_injOn_of_zero_section track hTrack hZero
    (fun b ↦ ⟨W b,hW b,hWB b,fun x hx y hy he ↦ congrArg Subtype.val
      ((hOpen b).injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) he)⟩)
  obtain ⟨d,hd,hd₁,hCover⟩ :=
    exists_uniform_closed_strip_subset (isOpen_iUnion hW) (fun b ↦ mem_iUnion.mpr ⟨b,hWB b⟩)
  let t : I := min a d
  have ht : 0 < t := lt_min ha hd
  have ht₁ : t < 1 := (min_le_left _ _).trans_lt ha₁
  let c (z : B × I) := track (z.1,inwardDepth t z.2)
  have hc : Continuous c :=
    hTrack.comp (continuous_fst.prodMk ((inwardDepth_continuous t).comp continuous_snd))
  have hinj : Injective c := by
    intro z w he
    have hz : (z.1,inwardDepth t z.2) ∈ (univ : Set B) ×ˢ Iic a :=
      ⟨mem_univ _,(inwardDepth_mem_Iic t z.2).trans (min_le_left _ _)⟩
    have hw : (w.1,inwardDepth t w.2) ∈ (univ : Set B) ×ˢ Iic a :=
      ⟨mem_univ _,(inwardDepth_mem_Iic t w.2).trans (min_le_left _ _)⟩
    have h := hInj hz hw he
    have hFst := congrArg (fun u : B × I ↦ u.1) h
    have hSnd := congrArg (fun u : B × I ↦ u.2) h
    exact Prod.ext hFst (inwardDepth_injective ht hSnd)
  let Q := (univ : Set B) ×ˢ Iio t
  have hQ : Q ⊆ ⋃ b, W b :=
    (prod_mono_right (fun _ (hx : _ ∈ Iio t) ↦ hx.le.trans (min_le_right _ _))).trans hCover
  have hQO : IsOpen Q := isOpen_univ.prod isOpen_Iio
  have hO (b : B) : IsOpen (track '' (Q ∩ W b)) := by
    have hImage : (fun z : ↥(W b) ↦ track z.val) '' ((↑) ⁻¹' Q : Set ↥(W b)) =
        track '' (Q ∩ W b) := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z.val,⟨hz,z.property⟩,rfl⟩
      · rintro ⟨z,⟨hz,hzW⟩,rfl⟩
        exact ⟨⟨z,hzW⟩,hz,rfl⟩
    rw [← hImage]
    exact (hOpen b).isOpenMap _ (hQO.preimage continuous_subtype_val)
  have hAll : track '' Q = ⋃ b, track '' (Q ∩ W b) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨b,hb⟩ := mem_iUnion.mp (hQ hz)
      exact mem_iUnion.mpr ⟨b,⟨z,⟨hz,hb⟩,rfl⟩⟩
    · intro hx
      obtain ⟨b,z,hz,rfl⟩ := mem_iUnion.mp hx
      exact ⟨z,hz.1,rfl⟩
  have hCore : c '' ((univ : Set B) ×ˢ Iio (1 : I)) = track '' Q := by
    ext x
    constructor
    · rintro ⟨⟨b,u⟩,hu,rfl⟩
      exact ⟨(b,inwardDepth t u),⟨mem_univ _,mul_lt_of_lt_one_right ht hu.2⟩,rfl⟩
    · rintro ⟨⟨b,v⟩,hv,rfl⟩
      obtain ⟨u,hu,h⟩ := inwardDepth_image_Iio ht ▸ hv.2
      exact ⟨(b,u),⟨mem_univ _,hu⟩,congrArg (fun a ↦ track (b,a)) h⟩
  exact ⟨t,ht,ht₁,c,hc.isClosedEmbedding hinj,hCore.symm ▸ hAll.symm ▸ isOpen_iUnion hO,
    fun _ _ ↦ rfl⟩

namespace MaterialCutOpen

/-- For the genuine cut-open boundary, the globalized track is a collar
of the actual boundary and every positive level consists of actual
interior points. This follows from global injectivity and the zero
section covering the whole boundary. -/
public theorem exists_native_inward_collar_of_local_products
    {M : Type*} [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M]
    {A : Set M} (hA : IsOpen A) [CompactSpace (MaterialCutOpen A)]
    (track : ↥(boundary A) × I → MaterialCutOpen A)
    (hTrack : Continuous track) (hZero : ∀ b, track (b,0) = b.val)
    (hLocal : ∀ b, ∃ W : Set (↥(boundary A) × I), IsOpen W ∧ (b,0) ∈ W ∧
      IsOpenEmbedding (fun z : W ↦ track z.val)) :
    ∃ a : I, 0 < a ∧ a < 1 ∧
      ∃ c : ↥(boundary A) × I → MaterialCutOpen A,
        IsClosedEmbedding c ∧ IsOpen (c '' ((univ : Set ↥(boundary A)) ×ˢ Iio (1 : I))) ∧
        (∀ b, c (b,0) = b.val) ∧
        (∀ b t, c (b,t) = track (b,inwardDepth a t)) ∧
        ∀ b t, 0 < t → (c (b,t)).project.val ∈ A := by
  let : T2Space (MaterialCutOpen A) := MaterialCutOpen.t2Space
  let : CompactSpace ↥(boundary A) := isCompact_iff_compactSpace.mp isCompact_boundary
  have hInj : Injective (fun b : ↥(boundary A) ↦ track (b,0)) := by
    intro b d he
    exact Subtype.ext ((hZero b).symm.trans (he.trans (hZero d)))
  obtain ⟨a,ha,ha₁,c,hc,hC,hRead⟩ := exists_global_inward_collar_of_local_products track hTrack hInj hLocal
  have hZ (b : ↥(boundary A)) : c (b,0) = b.val := by rw [hRead,inwardDepth_zero,hZero]
  refine ⟨a,ha,ha₁,c,hc,hC,hZ,hRead,?_⟩
  intro b t ht
  by_contra h
  have hSub : {x : MaterialCutOpen A | x.project.val ∈ A}ᶜ ⊆ boundary A := by
    rw [boundary_eq_compl_range_ofInterior hA,range_ofInterior hA]
  have hB : c (b,t) ∈ boundary A := hSub h
  let d : ↥(boundary A) := ⟨c (b,t),hB⟩
  have he : c (d,0) = c (b,t) := hZ d
  exact ht.ne' (congrArg Prod.snd (hc.injective he)).symm

end MaterialCutOpen

end LeanGeometry.Ilmanen1995
