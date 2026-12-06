module

public import LeanGeometry.Ilmanen1995.RegularBallUnmarkedVertexBankLimits
public import LeanGeometry.Ilmanen1995.RegularBallCrossingBankBasis
public import LeanGeometry.Ilmanen1995.CutOpenBoundaryComplement
import all LeanGeometry.Ilmanen1995.RegularBallUnmarkedEdgePatches

/-! # Local material geometry at original vertices of a cut prefix -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1

namespace MaterialFaceSlitFamily

variable {M : Type*} [TopologicalSpace M] {U : Set M}
  (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U)

/-- The closed traces of the cuts active in this prefix of one actual face. -/
@[expose] public noncomputable def prefixClosedSlits (n : ℕ) : Set M :=
  ⋃ d : {d : Fin (F.cuts f).length // d.val < n}, F.path ⟨f,d.val⟩ '' I

/-- The original material face with precisely this prefix removed. -/
@[expose] public noncomputable def prefixFace (n : ℕ) : Set M :=
  connectedComponentIn U (F.representative f).val \ F.prefixClosedSlits f n

@[simp] public theorem prefixFace_zero :
    F.prefixFace f 0 = connectedComponentIn U (F.representative f).val := by
  have h : IsEmpty {d : Fin (F.cuts f).length // d.val < 0} :=
    ⟨fun d ↦ (Nat.not_lt_zero _ d.property).elim⟩
  rw [prefixFace,prefixClosedSlits,iUnion_of_empty,sdiff_empty]

public theorem isClosed_prefixClosedSlits (n : ℕ) : IsClosed (F.prefixClosedSlits f n) :=
  isClosed_iUnion_of_finite fun d ↦ F.isClosed_closed_path ⟨f,d.val⟩

public theorem prefixClosedSlits_subset_closedFaceSlits (n : ℕ) :
    F.prefixClosedSlits f n ⊆ F.closedFaceSlits f := by
  intro x hx
  obtain ⟨d,hd⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨d.val,hd⟩

public theorem finalFace_subset_prefixFace (n : ℕ) : F.finalFace f ⊆ F.prefixFace f n :=
  fun _ hx ↦ ⟨hx.1,fun h ↦ hx.2 (F.prefixClosedSlits_subset_closedFaceSlits f n h)⟩

public theorem prefixFace_mono : Antitone (F.prefixFace f) := by
  intro a b hab x hx
  refine ⟨hx.1,fun h ↦ hx.2 ?_⟩
  obtain ⟨d,hd⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨⟨d.val,d.property.trans_le hab⟩,hd⟩

public theorem isOpen_prefixFace [LocallyConnectedSpace M] (hU : IsOpen U) (n : ℕ) :
    IsOpen (F.prefixFace f n) :=
  hU.connectedComponentIn.sdiff (F.isClosed_prefixClosedSlits f n)

/-- The material prefix is read by exactly the same planar segment
prefix in the chosen chart. -/
public theorem chart_image_prefixFace (n : ℕ) :
    (F.chart f) '' F.prefixFace f n =
      planarCrosscutDomain ((F.chart f) '' connectedComponentIn U (F.representative f).val)
        ((F.cuts f).take n) :=
  F.chart_image_materialCutPrefix f n

@[simp] public theorem prefixFace_length :
    F.prefixFace f (F.cuts f).length = F.finalFace f := by
  have hEq : F.prefixClosedSlits f (F.cuts f).length = F.closedFaceSlits f := by
    refine subset_antisymm (F.prefixClosedSlits_subset_closedFaceSlits f _) ?_
    intro x hx
    obtain ⟨d,hd⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨d,d.isLt⟩,hd⟩
  change connectedComponentIn U (F.representative f).val \
    F.prefixClosedSlits f (F.cuts f).length = _
  rw [hEq]
  rfl

/-- At an exterior point, only an endpoint of an already active cut
can obstruct the original local geometry. -/
public theorem notMem_prefixClosedSlits_iff (n : ℕ) {x : M}
    (hx : x ∉ connectedComponentIn U (F.representative f).val) :
    x ∉ F.prefixClosedSlits f n ↔ ∀ k : Fin (F.cuts f).length, k.val < n →
      x ≠ F.path ⟨f,k⟩ 0 ∧ x ≠ F.path ⟨f,k⟩ 1 := by
  constructor
  · intro h k hk
    refine ⟨fun he ↦ h (mem_iUnion.mpr ⟨⟨k,hk⟩,he.symm ▸ mem_image_of_mem _ ?_⟩),
      fun he ↦ h (mem_iUnion.mpr ⟨⟨k,hk⟩,he.symm ▸ mem_image_of_mem _ ?_⟩)⟩
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨zero_le_one,le_rfl⟩
  · intro h hHit
    obtain ⟨k,t,ht,he⟩ := mem_iUnion.mp hHit
    by_cases h0 : t = 0
    · subst t
      exact (h k.val k.property).1 he.symm
    by_cases h1 : t = 1
    · subst t
      exact (h k.val k.property).2 he.symm
    exact hx (F.open_path_subset_face ⟨f,k.val⟩
      ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm h0),lt_of_le_of_ne ht.2 h1⟩,he⟩)

/-- A window off the complete closed cut carrier has identical open
parts in the final face and in every prefix. -/
public theorem inter_prefixFace_eq_finalFace {W : Set M} (n : ℕ)
    (hW : Disjoint W (⋃ d : F.Cut, F.path d '' I)) :
    W ∩ F.prefixFace f n = W ∩ F.finalFace f := by
  refine subset_antisymm ?_ (inter_subset_inter_right W (F.finalFace_subset_prefixFace f n))
  rintro x ⟨hx,hA⟩
  refine ⟨hx,hA.1,fun h ↦ disjoint_left.mp hW hx ?_⟩
  obtain ⟨d,hd⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨⟨f,d⟩,hd⟩

end MaterialFaceSlitFamily

/-- Centered banks can be read on another ambient face when both faces
have the same material points throughout the actual bank window. -/
@[expose] public def MaterialCenteredBankFamily.changeFace
    {M : Type*} {ι : Type} [TopologicalSpace M] {A B : Set M} {x : M}
    (P : MaterialCenteredBankFamily A x ι)
    (h : P.banks.window ∩ A = P.banks.window ∩ B) :
    MaterialCenteredBankFamily B x ι where
  banks := ⟨P.banks.window,P.banks.isOpen_window,P.banks.mem_window,P.banks.bank,
    P.banks.open_bank,P.banks.connected_bank,P.banks.disjoint_bank,P.banks.union_bank.trans h⟩
  approaches := P.approaches
  shrink := P.shrink

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

/-- At a regular original vertex with no active cut on the selected
side, the actual prefix is one C² half-window. A cut at this point in
a later stage, or in another face, imposes no restriction. -/
public theorem exists_prefix_unmarkedVertexBankChart (hr : 0 ≤ r)
    (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U)
    (n j : ℕ) (i : Option (Fin D.n))
    (hC2 : ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    {x : M} (hx : x ∈ closure (connectedComponentIn U (F.representative f).val))
    (hxj : x ∈ (S.charts j).source)
    (hi : D.score i x = 0) (hOnly : ∀ k, k ≠ i → D.score k x ≠ 0)
    (hNo : x ∉ F.prefixClosedSlits f n) :
    ∃ B : UnmarkedVertexBankChart (F.prefixFace f n) D.graph x,
      ContDiffOn ℝ 2 ((S.charts j) ∘ B.chart)
        (Icc 0 B.radius ×ˢ Icc (-B.radius) B.radius) := by
  let a := S.charts j
  let C := connectedComponentIn U (F.representative f).val
  let seed := (F.representative f).val
  let s := D.faceScoreSide seed i
  obtain ⟨V,hV,hxV,hVS,hFace⟩ :=
    D.exists_local_face_iff_one_active_score hr (F.representative f).property hx j hxj i hi hOnly
  let G := ⋂ k : {k : Option (Fin D.n) // k ≠ i}, {z : M | D.score k.val z ≠ 0}
  have hG : IsOpen G :=
    isOpen_iInter_of_finite fun k ↦
      (isClosed_eq (D.continuous_score k.val) continuous_const).isOpen_compl
  have hxG : x ∈ G := mem_iInter.mpr fun k ↦ hOnly k.val k.property
  let T := (V \ F.prefixClosedSlits f n) ∩ G
  have hTo : IsOpen T := (hV.sdiff (F.isClosed_prefixClosedSlits f n)).inter hG
  have hTS : T ⊆ a.source := fun _ hz ↦ hVS hz.1.1
  let W := a '' T
  have hWo : IsOpen W := a.isOpen_image_of_subset_source hTo hTS
  have hxW : a x ∈ W := ⟨x,⟨⟨hxV,hNo⟩,hxG⟩,rfl⟩
  have hWT : W ⊆ a.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact a.map_source (hTS hz)
  let g (t : Plane) := s * D.score i (S.inverse j t)
  have hC : ContDiffOn ℝ 2 g a.target := contDiffOn_const.mul hC2
  have hInv (z : M) (hz : z ∈ a.source) : S.inverse j (a z) = z :=
    (S.inverse_eq j (a.map_source hz)).trans (a.left_inv hz)
  have hg0 : g (a x) = 0 := by
    change s * D.score i (S.inverse j (a x)) = 0
    rw [hInv x hxj,hi,mul_zero]
  have hs : s ≠ 0 := by
    rcases D.faceScoreSide_eq seed i with h | h <;> change D.faceScoreSide seed i ≠ 0 <;> rw [h] <;> norm_num
  have hReg : fderiv ℝ g (a x) ≠ 0 := by
    have hD := ((hC2.contDiffAt (a.open_target.mem_nhds (a.map_source hxj))).differentiableAt
      (by decide)).hasFDerivAt
    have hEq : fderiv ℝ g (a x) = s • fderiv ℝ (D.score i ∘ S.inverse j) (a x) :=
      (hD.const_smul s).fderiv
    rw [hEq]
    exact smul_ne_zero hs (D.regular j x hxj i hi)
  obtain ⟨q,hq⟩ := exists_independent_linear_score _ hReg
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Module.finrank_prod]
  obtain ⟨e,b,hb,hxe,heW,hTarget,hCenter,hCoord,_,hSmooth⟩ :=
    exists_rectangular_chart_of_independent_scalar_differentials hdim (by decide)
      hWo hxW (hC.mono hWT) q.contDiff.contDiffOn (by simpa [q.hasFDerivAt.fderiv] using hq)
  let φ := e.symm.trans a.symm
  have hφS : φ.source = e.target := by
    rw [OpenPartialHomeomorph.trans_source]
    change e.target ∩ e.symm ⁻¹' a.target = e.target
    apply inter_eq_left.mpr
    intro z hz
    exact hWT (heW (e.map_target hz))
  have hφ0 : φ 0 = x := by
    have h := e.left_inv hxe
    rw [hCenter] at h
    change a.symm (e.symm 0) = x
    rw [h,a.left_inv hxj]
  let δ := b / 2
  have hδ : 0 < δ := half_pos hb
  have hδb : δ < b := half_lt_self hb
  let Q := Icc (-δ) δ ×ˢ Icc (-δ) δ
  let O := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
  have hQT : Q ⊆ e.target := by
    rw [hTarget]
    have h : Icc (-δ) δ ⊆ Ioo (-b) b := fun _ hz ↦
      ⟨(neg_lt_neg hδb).trans_le hz.1,hz.2.trans_lt hδb⟩
    exact Set.prod_mono h h
  have hOT : O ⊆ e.target := (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hQT
  have hRead (z : Plane) (hz : z ∈ e.target) :
      (φ z ∈ F.prefixFace f n ↔ 0 < z.1) ∧ (φ z ∈ D.graph ↔ z.1 = 0) := by
    have hzW := heW (e.map_target hz)
    obtain ⟨p,hp,he⟩ := hzW
    have hφ : φ z = p := by
      change a.symm (e.symm z) = p
      rw [← he,a.left_inv (hTS hp)]
    have hF : g (e.symm z) = z.1 := by
      have h := congrArg Prod.fst (hCoord (e.map_target hz))
      rw [e.right_inv hz] at h
      simpa [hg0] using h.symm
    have hgP : g (e.symm z) = s * D.score i p := by
      rw [← he]
      change s * D.score i (S.inverse j (a p)) = s * D.score i p
      rw [hInv p (hTS hp)]
    rw [hφ,← hF,hgP]
    refine ⟨⟨fun h ↦ (hFace p hp.1.1).mp h.1,
      fun h ↦ ⟨(hFace p hp.1.1).mpr h,hp.1.2⟩⟩,?_⟩
    rw [mul_eq_zero,or_iff_right hs]
    constructor
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      by_cases hk' : k = i
      · exact hk' ▸ hk
      · exact ((mem_iInter.mp hp.2 ⟨k,hk'⟩) hk).elim
    · exact fun h ↦ mem_iUnion.mpr ⟨i,h⟩
  refine ⟨⟨φ,δ,hδ,hφ0,hφS.symm ▸ hQT,?_,?_⟩,?_⟩
  · ext p
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,h⟩
      exact mem_image_of_mem _ ⟨⟨((hRead z (hOT hz)).1.mp h),hz.1.2⟩,hz.2⟩
    · rintro ⟨z,hz,rfl⟩
      have hO : z ∈ O := ⟨⟨(neg_neg_of_pos hδ).trans hz.1.1,hz.1.2⟩,hz.2⟩
      exact ⟨mem_image_of_mem _ hO,(hRead z (hOT hO)).1.mpr hz.1.1⟩
  · ext p
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,h⟩
      exact mem_image_of_mem _ ⟨(hRead z (hOT hz)).2.mp h,hz.2⟩
    · rintro ⟨z,hz,rfl⟩
      have hz0 : z.1 = 0 := hz.1
      have hO : z ∈ O := ⟨hz0.symm ▸ ⟨neg_neg_of_pos hδ,hδ⟩,hz.2⟩
      exact ⟨mem_image_of_mem _ hO,(hRead z (hOT hO)).2.mpr hz0⟩
  have hHalf : Icc (0 : ℝ) δ ⊆ Icc (-δ) δ := fun _ hz ↦
    ⟨(neg_nonpos.mpr hδ.le).trans hz.1,hz.2⟩
  have hSmall : Icc 0 δ ×ˢ Icc (-δ) δ ⊆ e.target := (Set.prod_mono hHalf Subset.rfl).trans hQT
  refine (hSmooth.mono hSmall).congr ?_
  intro z hz
  exact a.right_inv (hWT (heW (e.map_target (hSmall hz))))

end RegularBallCoordinateArrangement
end LeanGeometry.Ilmanen1995
