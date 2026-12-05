module

public import LeanGeometry.Ilmanen1995.MinimizingOldSlitSplice
public import LeanGeometry.Ilmanen1995.CutOpenBoundaryComplement
public import LeanGeometry.Ilmanen1995.TransverseCornerCharts

/-! # Actual material prefix charts at an older slit -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open AffineMap Function Set Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1

variable {M : Type*} [TopologicalSpace M] [LocallyConnectedSpace M] {U : Set M}
  (F : MaterialFaceSlitFamily U)

/-- Transport the minimizing splice at an older slit to the actual
material prefix and its successor. The incoming side contains the
whole upper half-window before cutting and the two upper quarters
after cutting. The opposite material side is unchanged. -/
public theorem exists_material_earlier_slit_splice_chart
    (hU : IsOpen U) (f : ConnectedComponents ↥U)
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    {j k : Fin (F.cuts f).length} (hjk : j < k)
    {x y : ℂ}
    (hDir : (x,y) = (F.cuts f)[k.val] ∨ (y,x) = (F.cuts f)[k.val])
    (hx : x ∈ openSegment ℝ ((F.cuts f)[j.val]).1 ((F.cuts f)[j.val]).2) :
    let C := connectedComponentIn U (F.representative f).val
    let A := C \ ⋃ d : {d : Fin (F.cuts f).length // d.val < k.val}, F.path ⟨f,d.val⟩ '' I
    let T := F.path ⟨f,k⟩ '' I
    let S := F.path ⟨f,j⟩ '' I
    let a := (F.chart f).symm x
    ∃ (e : OpenPartialHomeomorph M Plane) (δ : ℝ), 0 < δ ∧ a ∈ e.source ∧ e a = 0 ∧
      e.target = slitTJunctionBox δ ∧
      (∀ v ∈ e.target, (F.chart f) (e.symm v) =
        x + v.1 • (((F.cuts f)[j.val]).2 - ((F.cuts f)[j.val]).1) + v.2 • (y-x)) ∧
      ∀ z ∈ e.source,
        (0 < (e z).2 → z ∈ A) ∧
        (0 < (e z).2 → (z ∈ A \ T ↔ (e z).1 ≠ 0)) ∧
        ((e z).2 ≤ 0 → (z ∈ A \ T ↔ z ∈ A)) ∧
        (z ∈ S ↔ (e z).2 = 0) ∧
        (z ∈ T ↔ (e z).1 = 0 ∧ 0 ≤ (e z).2) := by
  intro C A T S a
  let c := F.chart f
  let D := c '' C
  let L := F.cuts f
  let G := L.take k.val
  let p := L[k.val].1
  let q := L[k.val].2
  have hEq : L = G ++ (p,q) :: L.drop (k.val+1) := by
    symm
    calc
      _ = L.take k.val ++ L.drop k.val :=
        congrArg (L.take k.val ++ ·) (List.drop_eq_getElem_cons k.isLt).symm
      _ = L := List.take_append_drop _ _
  have hChain : ProperPlanarCrosscutChain D (G ++ (p,q) :: L.drop (k.val+1)) :=
    hEq ▸ F.chain f
  have hMinimum : PlanarCrosscutChainMinimizing D (G ++ (p,q) :: L.drop (k.val+1)) :=
    hEq ▸ hMin
  have hCS : C ⊆ c.source := subset_closure.trans (F.closure_source f)
  have hD : IsOpen D := c.isOpen_image_of_subset_source hU.connectedComponentIn hCS
  have he : L[j.val] ∈ G :=
    List.mem_take_iff_getElem.mpr ⟨j.val,lt_min hjk j.isLt,rfl⟩
  have hDir' : (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
    rcases hDir with h | h
    · exact Or.inl ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    · exact Or.inr ⟨congrArg Prod.snd h,congrArg Prod.fst h⟩
  obtain ⟨V,J,hVU,hUpper,hPost,hOther,hAxis⟩ :=
    hMinimum.exists_earlier_slit_splice_chart hD hChain hDir' he hx
  let D₀ := slitTJunctionBox J.radius
  have hD₀ : IsOpen D₀ := isOpen_Ioo.prod isOpen_Ioo
  let b := (J.chart.toOpenPartialHomeomorph.restrOpen D₀ hD₀).symm
  have hbT : b.target = D₀ := by
    change (J.chart.toOpenPartialHomeomorph.restrOpen D₀ hD₀).source = D₀
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact univ_inter _
  have hbS : b.source = J.chart '' D₀ := by
    calc
      b.source = b.symm '' b.target := b.symm_image_target_eq_source.symm
      _ = J.chart '' D₀ := by rw [hbT]; rfl
  have hDT : D ⊆ c.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact c.map_source (hCS hz)
  have hbST : b.source ⊆ c.target := by
    rw [hbS]
    exact J.box_subset.trans (hVU.trans hDT)
  have hJ0 : J.chart 0 = x := by simp [J.chart_apply]
  have h0 : (0 : Plane) ∈ D₀ :=
    ⟨⟨neg_neg_of_pos J.radius_pos,J.radius_pos⟩,neg_neg_of_pos J.radius_pos,J.radius_pos⟩
  have hxB : x ∈ b.source := by
    rw [hbS]
    exact ⟨0,h0,hJ0⟩
  have hca : c a = x := c.right_inv (hbST hxB)
  let e := c.trans b
  have haS : a ∈ e.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨c.map_target (hbST hxB),show c a ∈ b.source by rw [hca]; exact hxB⟩
  have heT : e.target = D₀ := by
    rw [OpenPartialHomeomorph.trans_target,inter_eq_left.mpr _,hbT]
    exact fun z hz ↦ hbST (b.map_target hz)
  have hTip : e a = 0 := by
    rw [OpenPartialHomeomorph.trans_apply,hca,← hJ0]
    exact J.chart.symm_apply_apply 0
  have hImageA : c '' A = planarCrosscutDomain D G := F.chart_image_materialCutPrefix f k.val
  have hImageT : c '' T = segment ℝ p q := by
    change c '' (F.path ⟨f,k⟩ '' I) = _
    rw [F.image_closed_path,image_image]
    exact (show EqOn (c ∘ c.symm) id (segment ℝ p q) from
      fun z hz ↦ c.right_inv (F.segment_target f k hz)).image_eq.trans (image_id _)
  have hImageS : c '' S = segment ℝ L[j.val].1 L[j.val].2 := by
    change c '' (F.path ⟨f,j⟩ '' I) = _
    rw [F.image_closed_path,image_image]
    exact (show EqOn (c ∘ c.symm) id _ from
      fun z hz ↦ c.right_inv (F.segment_target f j hz)).image_eq.trans (image_id _)
  have hPathSource (d : Fin L.length) : F.path ⟨f,d⟩ '' I ⊆ c.source :=
    (F.closed_path_subset_face_closure ⟨f,d⟩).trans (F.closure_source f)
  have hNew : segment ℝ x y = segment ℝ p q := by
    rcases hDir' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact segment_symm ℝ _ _
  refine ⟨e,J.radius,J.radius_pos,haS,hTip,heT,?_,?_⟩
  · intro v hv
    have hvB : v ∈ b.target := hbT.symm ▸ heT ▸ hv
    exact (c.right_inv (hbST (b.map_target hvB))).trans (J.chart_apply v)
  · intro z hz
    have hz0 : e z ∈ D₀ := heT ▸ e.map_source hz
    have hzSrc : z ∈ c.source := hz.1
    have hZ : J.chart (e z) = c z := b.left_inv hz.2
    have hRead {B : Set M} (hBS : B ⊆ c.source) : z ∈ B ↔ c z ∈ c '' B :=
      ⟨mem_image_of_mem c,fun ⟨w,hw,hwz⟩ ↦ c.injOn (hBS hw) hzSrc hwz ▸ hw⟩
    have hAz := (hRead (sdiff_subset.trans hCS : A ⊆ c.source)).trans
      (show c z ∈ c '' A ↔ c z ∈ planarCrosscutDomain D G by rw [hImageA])
    have hTz := (hRead (hPathSource k)).trans
      (show c z ∈ c '' T ↔ c z ∈ segment ℝ p q by rw [hImageT])
    have hBz : z ∈ A \ T ↔ c z ∈ planarCrosscutDomain D G \ segment ℝ p q := by
      change (z ∈ A ∧ z ∉ T) ↔ (c z ∈ planarCrosscutDomain D G ∧ c z ∉ segment ℝ p q)
      rw [hAz,hTz]
    refine ⟨fun h ↦ hAz.mpr (hZ ▸ hUpper (e z) hz0 h),?_,?_,?_,?_⟩
    · intro h
      exact hBz.trans (hZ ▸ hPost (e z) hz0 h)
    · intro h
      exact hBz.trans ((hZ ▸ hOther (e z) hz0 h).trans hAz.symm)
    · exact (hRead (hPathSource j)).trans (by rw [hImageS,← hZ]; exact J.old_slit (e z) hz0)
    · exact hTz.trans (by rw [← hNew,← hZ]; exact J.new_slit (e z) hz0)

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
