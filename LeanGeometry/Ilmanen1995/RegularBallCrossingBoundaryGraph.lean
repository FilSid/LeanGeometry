module

public import LeanGeometry.Ilmanen1995.RegularBallCrossingInwardGraphs
public import LeanGeometry.Ilmanen1995.RegularBallCutOpenFace
public import LeanGeometry.Ilmanen1995.MaterialBankEpigraphChart
import all LeanGeometry.Ilmanen1995.RegularBallCrossingBankBasis

/-! # Lifted physical boundary graphs at original two-score crossings -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Filter Function Metric Set Topology
open scoped ContDiff NNReal

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : ProperImmersedSurfaceSlice M E}
  {y : E} {r : ℝ} (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

private theorem crossingSide_eq_decide {R a b : ℝ} {s : Bool}
    (ha : a ∈ crossingOpenHalf R s) (h : 0 < b*a) :
    s = decide (0 < b) := by
  cases s
  · have ha' : a < 0 := ha.2
    have hb' : b < 0 := by
      by_contra! hb
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hb ha'.le)) h
    simp [not_lt_of_gt hb']
  · have ha' : 0 < a := ha.1
    exact (decide_eq_true (pos_of_mul_pos_left h ha'.le)).symm

omit [T2Space M] in
private theorem crossingBank_subsingleton
    {F : MaterialFaceSlitFamily U} {x : M} {i k : Option (Fin D.n)} {n : ℕ∞ω}
    (P : D.FinalCrossingPatch F x i k n) (f : ConnectedComponents ↥U) :
    Subsingleton (P.CrossingBankLabel f) := by
  let c := P.crossing.chart
  let seed := (F.representative f).val
  have hLabel (a : P.CrossingBankLabel f) :
      a.val = (decide (0 < D.faceScoreSide seed i), decide (0 < D.faceScoreSide seed k)) := by
    obtain ⟨z,hz⟩ := (P.isOpen_isConnected_sector P.crossing.radius_pos le_rfl
      a.val.1 a.val.2).2.nonempty
    have hA : z ∈ F.finalFace f := a.property.2 hz
    obtain ⟨q,hq,rfl⟩ := hz
    have hqT : q ∈ c.target :=
      FinalCrossingPatch.box_subset_target P le_rfl ⟨FinalCrossingPatch.crossingOpenHalf_subset_box
        P.crossing.radius_pos _ hq.1,FinalCrossingPatch.crossingOpenHalf_subset_box
          P.crossing.radius_pos _ hq.2⟩
    have hRead := P.crossing.coordinate_eq (c.map_target hqT)
    change c (c.symm q) = (D.score i (c.symm q),D.score k (c.symm q)) at hRead
    rw [c.right_inv hqT] at hRead
    have hg (l : Option (Fin D.n)) : 0 < D.faceScoreSide seed l * D.score l (c.symm q) :=
      D.faceScoreSide_mul_pos hA.1 l
    exact Prod.ext (crossingSide_eq_decide hq.1 ((congrArg Prod.fst hRead).symm ▸ hg i))
      (crossingSide_eq_decide hq.2 ((congrArg Prod.snd hRead).symm ▸ hg k))
  exact ⟨fun a b ↦ Subtype.ext ((hLabel a).trans (hLabel b).symm)⟩

/-- The actual visit over an original transverse crossing has a lifted
physical boundary graph. Its epigraph is obtained from the maximum of
the two native regular-score graphs in a single affine material frame. -/
public theorem exists_final_crossing_physicalBoundaryGraph [FiniteDimensional ℝ E]
    (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U) (j : ConnectedComponents ↥U → ℕ)
    (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
    (hMin : ∀ f, PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    (f : ConnectedComponents ↥U) (v : MaterialCutOpen (F.finalFace f))
    {i k : Option (Fin D.n)} (hik : i ≠ k)
    (hi : D.score i v.project.val = 0) (hk : D.score k v.project.val = 0) :
    Nonempty (PhysicalBoundaryGraph
      (fun q : MaterialCutOpen (F.finalFace f) ↦ F.chart f q.project.val)
      {q | q.project.val ∈ F.finalFace f} v) := by
  let : Finite (ConnectedComponents ↥U) := D.finite_material_faces hr
  let x := v.project.val
  let c := F.chart f
  have hx : x ∈ closure (connectedComponentIn U (F.representative f).val) :=
    closure_mono sdiff_subset v.project.property
  obtain ⟨P⟩ := D.exists_finalCrossingPatch hr F j hCharts hMin
    (by decide : (2 : ℕ∞ω) ≠ 0) hC2 hik hi hk
  let ι := P.CrossingBankLabel f
  let : Subsingleton ι := crossingBank_subsingleton D P f
  let R := P.crossing.radius / 2
  let B := P.centeredCrossingBanks f R (half_pos P.crossing.radius_pos)
    (half_lt_self P.crossing.radius_pos)
  let b := (MaterialBankGerm.equivBank B).symm v.side
  have hb : v.side.IsOn (B.banks.bank b) := by
    have he : v.side = MaterialBankGerm.ofBank B b :=
      ((MaterialBankGerm.equivBank B).apply_symm_apply v.side).symm
    exact he.symm ▸ (MaterialBankGerm.isOn_ofBank_iff B b).mpr (Eventually.of_forall fun _ h ↦ h)
  have hB : B.banks.bank b = B.banks.window ∩ F.finalFace f := by
    rw [← B.banks.union_bank]
    ext z
    constructor
    · exact fun hz ↦ mem_iUnion.mpr ⟨b,hz⟩
    · intro hz
      obtain ⟨l,hl⟩ := mem_iUnion.mp hz
      exact Subsingleton.elim l b ▸ hl
  obtain ⟨L,a,d,φ,ψ,K,ha,hd,hφ,hψ,_,_,hLip,hMaps,hFace⟩ :=
    D.exists_final_crossing_inwardGraphs hr hC2 F j hCharts hMin f hx hik hi hk
  let Φ := L.toHomeomorph.trans (Homeomorph.addLeft (c x))
  let e : OpenPartialHomeomorph Plane M := Φ.transOpenPartialHomeomorph c.symm
  let Q := Ioo (-a) a ×ˢ Ioo (-d) d
  have hQT : Q ⊆ e.source := hMaps
  have hZeroQ : (0 : Plane) ∈ Q := ⟨⟨neg_neg_of_pos ha,ha⟩,⟨neg_neg_of_pos hd,hd⟩⟩
  have hxS : x ∈ c.source := F.closure_source f hx
  have he0 : e 0 = x := by
    change c.symm (c x + L 0) = x
    rw [map_zero,add_zero,c.left_inv hxS]
  let W := Q ∩ (e.source ∩ e ⁻¹' B.banks.window)
  have hW : IsOpen W := (isOpen_Ioo.prod isOpen_Ioo).inter (e.isOpen_inter_preimage B.banks.isOpen_window)
  have he0W : e 0 ∈ B.banks.window := he0.symm ▸ B.banks.mem_window
  have h0 : (0 : Plane) ∈ W := ⟨hZeroQ,hQT hZeroQ,he0W⟩
  have hWS : W ⊆ e.source := fun _ h ↦ h.2.1
  have hWin : e '' W ⊆ B.banks.window := by
    rintro _ ⟨z,hz,rfl⟩
    exact hz.2.2
  have hRead (q : Plane) (hq : q ∈ W) : c (e q) = c x + L q := by
    change c (c.symm (c x + L q)) = _
    exact c.right_inv (hMaps hq.1)
  have hSide (q : Plane) (hq : q ∈ W) :
      e q ∈ B.banks.bank b ↔ max (φ q.1) (ψ q.1) < q.2 := by
    rw [hB]
    exact (and_iff_right hq.2.2).trans (hFace q hq.1).2.2.2.2.2.2
  have hLocal (z : ↥(closure (F.finalFace f))) :
      ∃ J : Type, Finite J ∧ Nonempty (MaterialCenteredBankFamily (F.finalFace f) z.val J) :=
    D.exists_centered_finalFace_banks hr hC2 F j hCharts hMin f z.property
  exact MaterialCutOpen.exists_physicalBoundaryGraph_of_bank_epigraph v B b hb L c e a
    (fun t ↦ max (φ t) (ψ t)) K W ha (by simp only [hφ,hψ,max_self]) hLip
    hW h0 hWS hWin he0 hRead hSide hLocal

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
