module

public import LeanGeometry.Ilmanen1995.RegularBallMarkedOriginalBankIncidence
public import LeanGeometry.Ilmanen1995.RegularBallCutOpenFace
public import LeanGeometry.Ilmanen1995.MaterialConvexBankLift
import all LeanGeometry.Ilmanen1995.RegularBallOriginalBankBasis
import all LeanGeometry.Ilmanen1995.RegularBallMarkedOriginalBankIncidence
import all LeanGeometry.Ilmanen1995.MaterialFaceLocalBanks
import all LeanGeometry.Ilmanen1995.MaterialSideGermGraphRayLabels

/-! # Fixed material shore limits at a smooth original-edge slit attachment -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => unitInterval

private theorem continuous_lift_in_one_convex_bank
    {M T : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace T] {A : Set M}
    {x : M} (B : MaterialCenteredBankFamily A x Bool) (s : Bool)
    (e : OpenPartialHomeomorph Plane M) {P : Set Plane} (hP : Convex ℝ P) (hPS : P ⊆ e.source)
    (hRead : B.banks.bank s = e '' P)
    (hLocal : ∀ y : ↥(closure A), ∃ ι : Type, Finite ι ∧ Nonempty (MaterialCenteredBankFamily A y.val ι))
    {v : T → M} (hv : Continuous v)
    (hW : ∀ t, v t ∈ B.banks.window) (hB : ∀ t, v t ∈ closure (B.banks.bank s))
    (hT : ∀ t, v t ∈ e.target) :
    ∃ l : T → MaterialCutOpen A, Continuous l ∧
      (∀ t, (l t).project.val = v t) ∧ (∀ t, (l t).side.IsOn (B.banks.bank s)) ∧
      ∀ (t : T) (g : MaterialCutOpen A), g.project.val = v t →
        g.side.IsOn (B.banks.bank s) → g = l t := by
  classical
  have hBA : B.banks.bank s ⊆ A :=
    (subset_iUnion B.banks.bank s).trans (B.banks.union_bank.symm ▸ inter_subset_right)
  let q (t : T) : ↥(closure A) := ⟨v t,closure_mono hBA (hB t)⟩
  have hG (t : T) : ∃! g : MaterialBankGerm A (v t), g.IsOn (B.banks.bank s) := by
    obtain ⟨ι,_,⟨C⟩⟩ := hLocal (q t)
    exact MaterialCutOpen.existsUnique_isOn_of_convex_bank B.banks s C (hW t) (hB t) e hP hPS
      hRead (hT t)
  let g (t : T) := Classical.choose (hG t).exists
  have hOn (t : T) : (g t).IsOn (B.banks.bank s) := Classical.choose_spec (hG t).exists
  let l (t : T) : MaterialCutOpen A := ⟨q t,g t⟩
  have hUnique (t : T) (u : MaterialCutOpen A) (hu : u.project = q t)
      (hOnU : u.side.IsOn (B.banks.bank s)) : u = l t := by
    rcases u with ⟨z,k⟩
    change z = q t at hu
    subst z
    exact congrArg (MaterialCutOpen.mk (q t)) ((hG t).unique hOnU (hOn t))
  have hProper := MaterialCutOpen.isProperMap_project hLocal
  refine ⟨l,?_,fun _ ↦ rfl,hOn,fun t u hu ↦ hUnique t u (Subtype.ext hu)⟩
  exact MaterialCutOpen.continuous_of_unique_project_on_bank (hv.subtype_mk _) l (fun _ ↦ rfl)
    B.banks s (fun t ↦ ⟨hW t,hOn t⟩) (fun t u hu hU ↦ hUnique t u hu hU.2) hProper.isClosedMap

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

/-- At a marked attachment, normalized true graph paths lift to each of
the two physical closed shores. The original outgoing port for a shore
and the inlet slit port on that shore have the very same limit intrinsic
germ. The two limits along the inlet slit remain different. -/
public theorem exists_marked_original_bank_tail_limits
    (hr : 0 ≤ r) (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U) [Finite (ConnectedComponents ↥U)]
    (j : ConnectedComponents ↥U → ℕ)
    (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
    (hMin : ∀ f, PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    (f : ConnectedComponents ↥U) (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : (F.chart f).symm z ∈ D.graph)
    {ι : Type*} [Finite ι] {α : ι → ℝ → M} {V : Set M} {n : ι ⊕ F.Cut → ℕ}
    {p : ∀ i, Fin (n i+1) → ℝ} (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
    (hCover : (⋃ d : Σ i, Fin (n i), periodicGraphClosedEdge (Sum.elim α F.path) p d) =
      D.graph ∪ ⋃ d : F.Cut, F.path d '' I)
    (hMark : (F.chart f).symm z ∈ V) :
    let x := (F.chart f).symm z
    let A := F.finalFace f
    let Γ := Sum.elim α F.path
    ∃ (B : MaterialCenteredBankFamily A x Bool) (hxA : x ∈ closure A)
      (e : OpenPartialHomeomorph Plane Plane) (δ : ℝ), 0 < δ ∧
      let a := S.charts (j f)
      let g := fun (s : Option Bool) (t : ℝ) ↦ a.symm (e.symm (match s with
        | none => (t,0)
        | some false => (0,-t)
        | some true => (0,t)))
      B.banks.window = a.symm '' (e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)) ∧
      (∀ s, B.banks.bank s = a.symm '' (slitHalfEdgePatch e s '' (Ioo 0 δ ×ˢ Ioo 0 δ))) ∧
      MaterialBankGerm.ofBank B false ≠ MaterialBankGerm.ofBank B true ∧
      ∃ ports : Option Bool ↪ {d : (Σ i, Fin (n i)) × Bool // periodicEdgeEndpoint Γ p d = x},
        (∀ s, ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧
          MapsTo (g s) (Ioo 0 ε) (periodicGraphOpenEdge Γ p (ports s).val.1)) ∧
        ∀ (s : Bool) (b : Option Bool), b = none ∨ b = some s →
          ∃ (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
            (L : ↥(Icc (0 : ℝ) η) → MaterialCutOpen A),
            let u (t : ↥(Icc (0 : ℝ) η)) : I := ⟨t.val,t.property.1,t.property.2.trans hη1⟩
            let c : MaterialCutOpen A := ⟨⟨x,hxA⟩,MaterialBankGerm.ofBank B s⟩
            Continuous L ∧
            (∀ t, (L t).project.val = slitDirectedEdgePath (materialSlitEdgePath Γ p) (ports b).val (u t)) ∧
            (∀ t, (L t).side.IsOn (B.banks.bank s)) ∧
            L ⟨0,le_rfl,hη.le⟩ = c ∧
            Tendsto L (comap (Subtype.val : ↥(Icc (0 : ℝ) η) → ℝ) (𝓝[Ioi 0] 0)) (𝓝 c) := by
  classical
  intro x A Γ
  let a := S.charts (j f)
  have hCS : closure (connectedComponentIn U (F.representative f).val) ⊆ a.source := by
    have h := F.closure_source f
    rwa [hCharts f, materialComplexChart_source] at h
  have hAS : A ⊆ a.source := sdiff_subset.trans (subset_closure.trans hCS)
  obtain ⟨e,δ,hδ,hCenter,hBox,hWo,hWT,hBanks,hDis,hUnion,hRay,hOld,hSlit,_,ports,hPort⟩ :=
    D.exists_marked_original_bank_endpoint_incidence_with_window hr hC2 F f (j f)
      (hCharts f) (hMin f) k hDir hGraph data hCover hMark
  let Q := Icc 0 δ ×ˢ Icc 0 δ
  let W := e.symm '' centeredBox δ
  let O (s : Bool) := slitHalfEdgePatch e s '' (Ioo 0 δ ×ˢ Ioo 0 δ)
  let g (s : Option Bool) (t : ℝ) := a.symm (e.symm (markedTrace s t))
  let d := e.symm.trans a.symm
  have h0B : (0 : Plane) ∈ centeredBox δ := ⟨⟨neg_neg_of_pos hδ,hδ⟩,⟨neg_neg_of_pos hδ,hδ⟩⟩
  have hBoxS : centeredBox δ ⊆ d.source := by
    intro q hq
    exact ⟨hBox ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩,
      hWT (mem_image_of_mem _ hq)⟩
  have hDx : d 0 = x := (hRay none).1
  have hzT : Complex.equivRealProdCLM z ∈ a.target :=
    hCenter ▸ hWT (mem_image_of_mem _ h0B)
  have hAt : a.symm (Complex.equivRealProdCLM z) = x :=
    (congrArg a.symm hCenter).symm.trans hDx
  have hxS : x ∈ a.source := hAt ▸ a.map_target hzT
  have hAx : a x = Complex.equivRealProdCLM z := by rw [← hAt,a.right_inv hzT]
  have hCoverO : W ∩ (a '' A) = O true ∪ O false := hUnion
  let Bc : MaterialFaceLocalBanks (a '' A) (a x) Bool :=
    ⟨W,hWo,⟨0,h0B,hCenter.trans hAx.symm⟩,O,fun s ↦ (hBanks s).1,fun s ↦ (hBanks s).2.1,by
      intro s t hst
      cases s <;> cases t <;> first | exact (hst rfl).elim | exact hDis | exact hDis.symm,by
      rw [hCoverO]
      ext v
      simp only [mem_iUnion,mem_union]
      exact ⟨fun ⟨b,hb⟩ ↦ by cases b; exact Or.inr hb; exact Or.inl hb,
        fun h ↦ h.elim (fun hv ↦ ⟨true,hv⟩) (fun hv ↦ ⟨false,hv⟩)⟩⟩
  let B₀ := Bc.ofChart a hAS hxS hWT
  have hRead (s : Bool) : B₀.bank s = d '' bankRect δ (some s) := by
    change a.symm '' O s = _
    rw [show O s = _ from slit_bank_rect e δ s,image_image]
    rfl
  have hWin : B₀.window = d '' centeredBox δ := by
    change a.symm '' (e.symm '' centeredBox δ) = _
    rw [image_image]
    rfl
  have hPₛ (s : Bool) : bankRect δ (some s) ⊆ d.source := (bankRect_subset hδ _).trans hBoxS
  have hCv (s : Bool) : Convex ℝ (bankRect δ (some s)) := by
    cases s
    · exact (convex_Ioo _ _).prod (convex_Ioo _ _)
    · exact (convex_Ioo _ _).prod (convex_Ioo _ _)
  obtain ⟨hApproach,hShrink⟩ := exists_stable_rectangular_window d.symm B₀ hδ hDx
    (hBoxS h0B) hWin some hRead hPₛ
  let B : MaterialCenteredBankFamily A x Bool := ⟨B₀,hApproach,hShrink⟩
  have hLocal (v : ↥(closure A)) := D.exists_centered_finalFace_banks hr hC2 F j hCharts hMin f v.property
  have hClose : x ∈ closure A := closure_mono
    ((subset_iUnion B₀.bank false).trans (B₀.union_bank.symm ▸ inter_subset_right)) (hApproach false)
  let x' : ↥(closure A) := ⟨x,hClose⟩
  have hDifferent : MaterialBankGerm.ofBank B false ≠ MaterialBankGerm.ofBank B true := by
    intro h
    exact Bool.false_ne_true ((MaterialBankGerm.equivBank B).injective (by simpa only
      [MaterialBankGerm.equivBank_apply] using h))
  refine ⟨B,hClose,e,δ,hδ,rfl,fun _ ↦ rfl,hDifferent,ports,hPort,?_⟩
  intro s b hb
  have hRayW (t : ℝ) (ht : t ∈ Ioo 0 δ) : g b t ∈ B₀.window ∧ g b t ∈ d.target := by
    have hZ : markedTrace b t ∈ centeredBox δ := by
      have hz : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ,hδ⟩
      have ht' : t ∈ Ioo (-δ) δ := ⟨hz.1.trans ht.1,ht.2⟩
      cases b with
      | none => exact ⟨ht',hz⟩
      | some k => cases k
                  · exact ⟨hz,neg_lt_neg ht.2,(neg_neg_of_pos ht.1).trans hδ⟩
                  · exact ⟨hz,ht'⟩
    exact ⟨hWin.symm ▸ mem_image_of_mem _ hZ,d.map_source (hBoxS hZ)⟩
  have hRayB (t : ℝ) (ht : t ∈ Icc 0 δ) : g b t ∈ closure (B₀.bank s) := by
    have hM : g b t ∈ a.symm '' (slitHalfEdgePatch e s '' Q) := by
      rcases hb with rfl | rfl
      · exact (hSlit s (mem_image_of_mem _ ht)).2
      · exact (hOld s (mem_image_of_mem _ ht)).2
    obtain ⟨v,hv,he⟩ := hM
    rw [← he]
    have hC : v ∈ closure (O s) := (hBanks s).2.2.1.symm ▸ hv
    change a.symm v ∈ closure (a.symm '' O s)
    exact mem_closure_image (a.symm.continuousAt ((hBanks s).2.2.2 hv)) hC
  obtain ⟨ε,hε,hεδ,hMap⟩ := hPort b
  obtain ⟨θ,hθ,hθ1,hTail⟩ := data.exists_directedTail_subset_materialRay (ports b).val hε
    (((hRay b).2).mono (Icc_subset_Icc le_rfl hεδ)) ((hRay b).1.trans (ports b).property.symm) hMap
  let η := θ/2
  have hη : 0 < η := half_pos hθ
  have hη1 : η ≤ 1 := (half_le_self hθ.le).trans hθ1
  let J := ↥(Icc (0 : ℝ) η)
  let u (t : J) : I := ⟨t.val,t.property.1,t.property.2.trans hη1⟩
  let P := slitDirectedEdgePath (materialSlitEdgePath Γ p) (ports b).val
  let v (t : J) := P (u t)
  have hz : v ⟨0,le_rfl,hη.le⟩ = x := by
    change P 0 = x
    exact (data.directedPath_start _).trans (ports b).property
  have hv : Continuous v := (data.directedPath_embedding _).continuous.comp (continuous_subtype_val.subtype_mk _)
  have hDest (t : J) : v t ∈ B₀.window ∧ v t ∈ d.target ∧ v t ∈ closure (B₀.bank s) := by
    by_cases h : t.val = 0
    · have ht : t = ⟨0,le_rfl,hη.le⟩ := Subtype.ext h
      rw [ht,hz]
      exact ⟨B₀.mem_window,hDx ▸ d.map_source (hBoxS h0B),hApproach s⟩
    · have ht : (u t).val ∈ Ioo 0 θ :=
        ⟨lt_of_le_of_ne t.property.1 (Ne.symm h),t.property.2.trans_lt (half_lt_self hθ)⟩
      obtain ⟨t',ht',he⟩ := hTail (u t) ht
      have htδ : t' ∈ Ioo 0 δ := ⟨ht'.1,ht'.2.trans_le hεδ⟩
      change g b t' = v t at he
      rw [← he]
      exact ⟨(hRayW t' htδ).1,(hRayW t' htδ).2,hRayB t' (Ioo_subset_Icc_self htδ)⟩
  obtain ⟨L,hL,hP,hOn,hUnique⟩ := continuous_lift_in_one_convex_bank B s d (hCv s)
    (hPₛ s) (hRead s) hLocal hv (fun t ↦ (hDest t).1) (fun t ↦ (hDest t).2.2) (fun t ↦ (hDest t).2.1)
  let c : MaterialCutOpen A := ⟨x',MaterialBankGerm.ofBank B s⟩
  have hAt : L ⟨0,le_rfl,hη.le⟩ = c :=
    (hUnique _ c hz.symm ((MaterialBankGerm.isOn_ofBank_iff B s).mpr
      (Eventually.of_forall fun _ h ↦ h))).symm
  refine ⟨η,hη,hη1,L,hL,hP,hOn,hAt,?_⟩
  have hFil : comap (Subtype.val : J → ℝ) (𝓝[Ioi 0] 0) ≤ 𝓝 (⟨0,le_rfl,hη.le⟩ : J) := by
    rw [nhds_induced]
    exact comap_mono nhdsWithin_le_nhds
  change Tendsto L (comap (Subtype.val : J → ℝ) (𝓝[Ioi 0] 0)) (𝓝 c)
  rw [← hAt]
  exact (hL.tendsto _).mono_left hFil

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
