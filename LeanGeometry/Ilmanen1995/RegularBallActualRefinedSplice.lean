module

public import LeanGeometry.Ilmanen1995.RegularBallOriginalTipNativePairs
public import LeanGeometry.Ilmanen1995.MaterialNewSlitShoreCompression
public import LeanGeometry.Ilmanen1995.MaterialNewSlitOldBoundaryContacts
public import LeanGeometry.Ilmanen1995.MaterialPrefixStepShoreComparison
public import LeanGeometry.Ilmanen1995.MaterialObservedRefinedSplice
public import LeanGeometry.Ilmanen1995.MaterialBoundaryCornerPortMatch
public import LeanGeometry.Ilmanen1995.CrosscutBoundarySpliceComparison
public import LeanGeometry.Ilmanen1995.RegularBallEarlierSlitTip
public import LeanGeometry.Ilmanen1995.MaterialEarlierSlitPrefixSplice

/-! # The actual refined splice at either kind of material tip -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open AffineMap Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1

variable {M E J : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Finite J]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)
  {U : Set M} (F : MaterialFaceSlitFamily U) (j : ConnectedComponents ↥U → ℕ)
  (hCharts : ∀ g, F.chart g = materialComplexChart (S.charts (j g)))
  (hMin : ∀ g, PlanarCrosscutChainMinimizing
    (F.chart g '' connectedComponentIn U (F.representative g).val) (F.cuts g))
  (f : ConnectedComponents ↥U) (α : J → ℝ → M)
  {n : J ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}

local notation "Γ" => Sum.elim α F.path
local notation "Shore" => F.RefinedBoundaryOpenShore α p f
local notation "Edge" => Σ i : J ⊕ F.Cut, Fin (n i)
local notation "edge" => fun s : Shore ↦ Sigma.fst s
local notation "C" => F.finalFace f

variable (data : MaterialIntervalSubdivision (Sum.elim α F.path)
  (materialIntervalEndpointSet (Sum.elim α F.path)) n p)
  (k : Fin (F.cuts f).length)

local notation "A" => F.prefixFace f k.val
local notation "B" => F.prefixFace f (k.val+1)
local notation "Ret[" d "]" => F.RetainedBoundaryShore (fun _ ↦ d) edge
set_option quotPrecheck false in
local notation "N" => n (Sum.inr ⟨f,k⟩)

include j hCharts hMin data in
set_option maxHeartbeats 1100000 in
/-- The actual single-step boundary is the candidate refined splice. A tip
may lie on the original graph or in the interior of an earlier slit. The
native endpoint tables and ordered signed chains decide the orientation.
No post-cut successor or endpoint pairing is assumed. -/
public theorem exists_actual_refinedSplice_at_cut
    (hr : 0 ≤ r) (hUEq : U = S.position ⁻¹' Metric.ball y r \ D.graph)
    (hC2 : ∀ l i, ContDiffOn ℝ 2 (D.score l ∘ S.inverse i) (S.charts i).target)
    (hOld : (⋃ i, α i '' I) = D.graph)
    (hU : IsOpen U) (hOutside : ∀ i, Disjoint (α i '' I) U)
    [Finite (ConnectedComponents ↥U)]
    (catalog : ∀ e : Edge, MaterialOpenEdgeLiftCatalog C
      (fun t : I° ↦ periodicGraphEdgePath Γ p e t.val) (F.RefinedOpenShoreLabel α p f e))
    (L : Shore → I → ↥(MaterialCutOpen.boundary C))
    (hRead : ∀ s t, (L s t).val.project.val = periodicGraphEdgePath Γ p s.1 t.val)
    (hL : ∀ s, Continuous (L s))
    (hNative : ∀ s (t : I°), (L s (MaterialCutOpen.openUnitParam t)).val = (catalog s.1).lift s.2 t)
    (hSign : ∀ (c : Fin (F.cuts f).length) (e : Fin (n (Sum.inr ⟨f,c⟩))) (b : Bool) (t : I°),
      let physical : Edge := ⟨Sum.inr ⟨f,c⟩,e⟩
      @MaterialOpenEdgeLiftCatalog.lift M _ (F.finalFace f)
        (fun t : ↥(Ioo (0 : ℝ) 1) ↦ periodicGraphEdgePath Γ p physical t.val)
        (MaterialFaceSlitFamily.RefinedOpenShoreLabel (n := n) F α p f physical)
        (catalog physical) ⟨some b,⟨c,rfl⟩⟩ t =
        @MaterialFaceSlitFamily.refinedSlitOpenEdgeLift M J _ _ U
          (materialIntervalEndpointSet (Sum.elim α F.path)) _ F α n p data
          hU hOutside f ⟨c,e⟩ b
          (@MaterialFaceSlitFamily.refinedSlitParameter M J _ U
            (materialIntervalEndpointSet (Sum.elim α F.path)) F α n p data f ⟨c,e⟩ t))
    (P₀ : MaterialCutOpen.RetainedBoundaryPresentation A C
      ((⋃ i, α i '' I) ∪ F.prefixSlitCarrier (fun _ ↦ k.val)))
    (P₁ : MaterialCutOpen.RetainedBoundaryPresentation B C
      ((⋃ i, α i '' I) ∪ F.prefixSlitCarrier (fun _ ↦ k.val+1)))
    (hLocal₀ : ∀ x : ↥(closure C), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι))
    (hLocal₁ : ∀ x : ↥(closure C), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily B x.val ι))
    (hP₀ : ∀ w, (P₀.map w).val = MaterialCutOpen.forgetCuts
      (F.finalFace_subset_prefixFace f k.val) hLocal₀ w.val.val)
    (hP₁ : ∀ w, (P₁.map w).val = MaterialCutOpen.forgetCuts
      (F.finalFace_subset_prefixFace f (k.val+1)) hLocal₁ w.val.val)
    {m₀ m₁ : ℕ}
    (i₀ : Fin m₀ ≃ Ret[k.val]) (i₁ : Fin m₁ ≃ Ret[k.val+1])
    (start₀ : Fin m₀ → Bool) (start₁ : Fin m₁ → Bool)
    (old : Equiv.Perm (Fin m₀)) (fine : Equiv.Perm (Fin m₁))
    (H₀ : SlitBoundaryOccurrence old ≃ₜ ↥(MaterialCutOpen.boundary A))
    (H₁ : SlitBoundaryOccurrence fine ≃ₜ ↥(MaterialCutOpen.boundary B))
    (hH₀ : ∀ i t, H₀ (slitBoundaryPoint old i t) =
      slitDirectedEdgePath (F.retainedBoundaryShoreLift f (fun _ ↦ k.val) α data P₀ edge L hRead)
        (i₀ i,start₀ i) t)
    (hH₁ : ∀ i t, H₁ (slitBoundaryPoint fine i t) =
      slitDirectedEdgePath (F.retainedBoundaryShoreLift f (fun _ ↦ k.val+1) α data P₁ edge L hRead)
        (i₁ i,start₁ i) t) :
    let lengths : Bool → ℕ := fun _ ↦ N
    ∃ (q : Equiv.Perm (Fin m₀)) (a b : Fin m₀) (positive : ∀ s, 0 < lengths s)
      (labels : Fin m₀ ⊕ (Σ s : Bool, Fin (lengths s)) ≃ Fin m₁)
      (J₀ : SlitBoundaryOccurrence q ≃ₜ ↥(MaterialCutOpen.boundary A))
      (J₁ : SlitBoundaryOccurrence (labels.permCongr (slitBoundaryRefinedSplice q a b lengths positive))
        ≃ₜ ↥(MaterialCutOpen.boundary B))
      (cycles : EdgeSideOrbit (labels.permCongr (slitBoundaryRefinedSplice q a b lengths positive)) ≃
        EdgeSideOrbit (slitBoundaryCycleSplice q a b)),
      (J₀ (slitBoundaryCorner q a)).val.project.val = F.path ⟨f,k⟩ 0 ∧
      (J₀ (slitBoundaryCorner q b)).val.project.val = F.path ⟨f,k⟩ 1 ∧
      ¬q.SameCycle a b ∧
      (∀ d, (J₁ (slitBoundaryCorner _ (labels (Sum.inl d)))).val.project.val =
        (J₀ (slitBoundaryCorner q d)).val.project.val) ∧
      ∀ u, cycles (edgeSideOrbitOf _ (labels u)) =
        edgeSideOrbitOf (slitBoundaryCycleSplice q a b) (slitBoundarySpliceContract lengths u) := by
  subst U
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  intro lengths
  let N₀ := n (Sum.inr ⟨f,k⟩)
  let R₀ := F.retainedBoundaryShoreLift f (fun _ ↦ k.val) α data P₀ (fun s : F.RefinedBoundaryOpenShore α p f ↦ Sigma.fst s) L hRead
  let R₁ := F.retainedBoundaryShoreLift f (fun _ ↦ k.val+1) α data P₁ (fun s : F.RefinedBoundaryOpenShore α p f ↦ Sigma.fst s) L hRead
  let hl : ∀ s, 0 < lengths s := fun _ ↦ (data.ordered (Sum.inr ⟨f,k⟩)).1
  let e : Fin m₀ ⊕ (Σ s : Bool, Fin (lengths s)) ≃ Fin m₁ :=
    ((i₀.sumCongr (Equiv.refl _)).trans (F.retainedBoundaryShoreStepEquiv f α p k)).trans i₁.symm
  let oldLift := R₀ ∘ i₀
  let fineLift := R₁ ∘ i₁
  have hSigns (d : MaterialFaceSlitFamily.RefinedSlitIndex F (n := n) f) (s : Bool) (t : I°) :
      (L ⟨(⟨Sum.inr ⟨f,d.1⟩,d.2⟩ : Σ i : J ⊕ F.Cut, Fin (n i)),⟨some s,⟨d.1,rfl⟩⟩⟩
        (MaterialCutOpen.openUnitParam t)).val =
        F.refinedSlitOpenEdgeLift α data hU hOutside f d s (F.refinedSlitParameter α data f d t) :=
    (hNative _ t).trans (hSign d.1 d.2 s t)
  let port := (F.RetainedBoundaryShore (fun _ ↦ k.val)
    (fun s : F.RefinedBoundaryOpenShore α p f ↦ Sigma.fst s)) × Bool
  let carry (u : port) := (F.retainedBoundaryShoreStepEmbedding f α p k.val u.1,u.2)
  let tip (b : Bool) := F.path ⟨f,k⟩ (if b then 1 else 0)
  let cell (b : Bool) := materialSubdivisionCellIndex b (⟨0,hl false⟩ : Fin N₀)
  have hTip (b : Bool) :
      ∃ (pre : Bool → port) (v : ↥(MaterialCutOpen.boundary (F.prefixFace f k.val))),
        v.val.project.val = tip b ∧
        (∀ u, materialShoreEndpointAt R₀ u = v ↔ ∃ s : Bool, u = pre s) ∧
        (∀ s, materialShoreEndpointAt R₁ (carry (pre s)) =
          materialShoreEndpointAt R₁ (F.newSlitRetainedBoundaryShore f α p k s (cell b),b)) ∧
        ∀ u w, (materialShoreEndpointAt R₀ u).val.project.val = tip b →
          materialShoreEndpointAt R₀ u ≠ v →
          (materialShoreEndpointAt R₀ u = materialShoreEndpointAt R₀ w ↔
            materialShoreEndpointAt R₁ (carry u) = materialShoreEndpointAt R₁ (carry w)) := by
    by_cases hGraph : tip b ∈ D.graph
    · obtain ⟨pre,v,_,hx,hAt,hExact,hPost⟩ := D.exists_native_original_tip_ports F j hCharts hMin f α
        data hr hC2 hOld catalog L hL hRead hNative k P₀ P₁ b hGraph
      refine ⟨pre,v,hx,?_,hPost,?_⟩
      · intro u
        exact ⟨fun he ↦ (hExact u).mp ((congrArg (fun z : ↥(MaterialCutOpen.boundary (F.prefixFace f k.val)) ↦
          z.val.project.val) he).trans hx), fun ⟨s,hs⟩ ↦ hs ▸ hAt s⟩
      · intro u w hu hn
        obtain ⟨s,rfl⟩ := (hExact u).mp hu
        exact (hn (hAt s)).elim
    · obtain ⟨oldCut,hlt,hIn⟩ := D.slit_tip_in_earlier_openSegment_of_off_graph hr F f k b hGraph
      let x := if b then ((F.cuts f)[k.val]).2 else ((F.cuts f)[k.val]).1
      let y := if b then ((F.cuts f)[k.val]).1 else ((F.cuts f)[k.val]).2
      have hDir : (F.cuts f)[k.val] = if b then (y,x) else (x,y) := by
        cases b <;> exact (Prod.eta _).symm
      have hX : (F.chart f).symm x = tip b := by
        cases b
        · change (F.chart f).symm _ = (F.chart f).symm (lineMap _ _ (0 : ℝ))
          rw [lineMap_apply_zero]
          rfl
        · change (F.chart f).symm _ = (F.chart f).symm (lineMap _ _ (1 : ℝ))
          rw [lineMap_apply_one]
          rfl
      have hMarks : F.endpoints ⊆ materialIntervalEndpointSet (Sum.elim α F.path) := by
        rintro _ ⟨⟨c,b⟩,rfl⟩
        cases b
        · exact Or.inl ⟨Sum.inr c,rfl⟩
        · exact Or.inr ⟨Sum.inr c,rfl⟩
      obtain ⟨pre,child,_,sign,v,hv,hChild,_,hExact,hPairs,hDistinct,hPersist⟩ :=
        F.exists_earlierSlit_prefix_splice_ports f α data hU hOutside (hMin f) L hRead hL hSigns
          hMarks hlt b hDir hIn P₀ P₁ hLocal₀ hLocal₁ hP₀ hP₁
      have hInjective : Function.Injective sign := by
        intro u w he
        apply hDistinct
        change materialShoreEndpointAt R₁ (carry (pre u)) =
          materialShoreEndpointAt R₁ (carry (pre w))
        exact (hPairs u).trans ((congrArg (fun s ↦ materialShoreEndpointAt R₁
          (F.newSlitRetainedBoundaryShore f α p k s child,b)) he).trans (hPairs w).symm)
      let signs := Equiv.ofBijective sign ⟨hInjective,Finite.surjective_of_injective hInjective⟩
      have hCell : child = cell b := by
        apply Fin.ext
        cases b
        · exact hChild
        · change child.val = N₀ - 1 - 0
          change child.val + 1 = N₀ at hChild
          omega
      refine ⟨pre ∘ signs.symm,v,hv.trans hX,?_,?_,?_⟩
      · intro u
        rw [hExact]
        exact ⟨fun ⟨s,hs⟩ ↦ ⟨signs s,hs.symm.trans (congrArg pre (signs.symm_apply_apply s)).symm⟩,
          fun ⟨s,hs⟩ ↦ ⟨signs.symm s,hs.symm⟩⟩
      · intro s
        have hSignEq : sign (signs.symm s) = s := signs.apply_symm_apply s
        simpa only [Function.comp_apply,hCell,hSignEq] using hPairs (signs.symm s)
      · intro u w hu hn
        exact hPersist u w (hu.trans hX.symm) hn
  obtain ⟨pre₀,v₀,hx₀,hExact₀,hNew₀,hPersist₀⟩ := hTip false
  obtain ⟨pre₁,v₁,hx₁,hExact₁,hNew₁,hPersist₁⟩ := hTip true
  have hAt₀ (s : Bool) : materialShoreEndpointAt R₀ (pre₀ s) = v₀ :=
    (hExact₀ _).mpr ⟨s,rfl⟩
  have hAt₁ (s : Bool) : materialShoreEndpointAt R₀ (pre₁ s) = v₁ :=
    (hExact₁ _).mpr ⟨s,rfl⟩
  obtain ⟨a,ha,left,hleft⟩ := exists_materialBoundaryCorner_portMatch R₀ i₀ start₀ old H₀ hH₀
    pre₀ (fun u ↦ by rw [hAt₀ false]; exact hExact₀ u)
  obtain ⟨b,hb,right,hright⟩ := exists_materialBoundaryCorner_portMatch R₀ i₀ start₀ old H₀ hH₀
    pre₁ (fun u ↦ by rw [hAt₁ false]; exact hExact₁ u)
  have ha₀ : (H₀ (slitBoundaryCorner old a)).val.project.val = F.path ⟨f,k⟩ 0 := by
    rw [ha,hAt₀]
    exact hx₀
  have hb₁ : (H₀ (slitBoundaryCorner old b)).val.project.val = F.path ⟨f,k⟩ 1 := by
    rw [hb,hAt₁]
    exact hx₁
  have hAChart : F.chart f (F.path ⟨f,k⟩ 0) = ((F.cuts f)[k.val]).1 := by
    unfold MaterialFaceSlitFamily.path
    rw [lineMap_apply_zero]
    exact (F.chart f).right_inv (F.segment_target f k (left_mem_segment ℝ _ _))
  have hBChart : F.chart f (F.path ⟨f,k⟩ 1) = ((F.cuts f)[k.val]).2 := by
    unfold MaterialFaceSlitFamily.path
    rw [lineMap_apply_one]
    exact (F.chart f).right_inv (F.segment_target f k (right_mem_segment ℝ _ _))
  obtain ⟨_,_,_,hab,_⟩ := D.exists_actual_cut_prefix_splice_complement_labels hr F f k old H₀ a b
    ((congrArg (F.chart f) ha₀).trans hAChart) ((congrArg (F.chart f) hb₁).trans hBChart)
  have hEach (s : Bool) : ∃ shore : I → ↥(MaterialCutOpen.boundary (F.prefixFace f (k.val+1))),
      (∀ u v : Fin N₀, u.val = 0 → v.val+1 = N₀ →
        shore 0 = R₁ (F.newSlitRetainedBoundaryShore f α p k s u) 0 ∧
        shore 1 = R₁ (F.newSlitRetainedBoundaryShore f α p k s v) 1) := by
    obtain ⟨shore,_,_,_,hEnds,_⟩ := F.exists_compressed_newSlitShore f α data hU hOutside
      L hRead hL hSigns k P₁ hLocal₁ hP₁ s false
    exact ⟨shore,hEnds⟩
  choose shore hEnds using hEach
  have hNpos : 0 < N₀ := (data.ordered (Sum.inr ⟨f,k⟩)).1
  let terminal : Fin N₀ := ⟨N₀-1,by omega⟩
  have hTerminal : terminal.val+1 = N₀ := by
    change N₀-1+1 = N₀
    omega
  have hFirst (s : Bool) : shore s 0 = fineLift (e (Sum.inr ⟨s,⟨0,hl s⟩⟩)) 0 := by
    simpa [fineLift,e] using (hEnds s ⟨0,hl s⟩ terminal rfl hTerminal).1
  have hLast (s : Bool) (l : Fin N₀) (hlast : l.val+1 = N₀) :
      shore s 1 = fineLift (e (Sum.inr ⟨s,l⟩)) 1 := by
    simpa [fineLift,e] using (hEnds s ⟨0,hl s⟩ l rfl hlast).2
  have hInternal (s : Bool) (l m : Fin N₀) (h : l.val+1 = m.val) :
      fineLift (e (Sum.inr ⟨s,l⟩)) 1 = fineLift (e (Sum.inr ⟨s,m⟩)) 0 := by
    have hLabel (t : Fin N₀) : i₁ (e (Sum.inr ⟨s,t⟩)) =
        F.retainedNativeSlitShore α (p := p) f (fun _ ↦ k.val+1) ⟨k,t⟩ s (Nat.lt_succ_self _) := by
      change i₁ (i₁.symm (F.retainedBoundaryShoreStepEquiv f α p k (Sum.inr ⟨s,t⟩))) = _
      rw [i₁.apply_symm_apply,F.retainedBoundaryShoreStepEquiv_inr]
      apply Subtype.ext
      exact F.newSlitRetainedBoundaryShore_val f α p k s t
    change R₁ (i₁ (e (Sum.inr ⟨s,l⟩))) 1 = R₁ (i₁ (e (Sum.inr ⟨s,m⟩))) 0
    rw [hLabel,hLabel]
    exact (F.retained_newSlit_consecutive_endpoints_eq_iff α data f (fun _ ↦ k.val+1)
      hU hOutside L P₁ hRead hL hSigns hLocal₁ hP₁ k rfl l m (Fin.ext h) s s).mpr rfl
  have hLiftAB (x : ↥(closure (F.prefixFace f (k.val+1)))) : ∃ ι : Type, Nonempty (MaterialCenteredBankFamily (F.prefixFace f k.val) x.val ι) := by
    have hx := closure_mono (F.prefixFace_mono f (Nat.le_succ k.val)) x.property
    obtain ⟨ι,_,hBank⟩ := D.exists_centered_prefixFace_banks F j hCharts hMin hr hC2 f k.val hx
    exact ⟨ι,hBank⟩
  have hRetain (d : Fin m₀) :
      i₁ (e (Sum.inl d)) = F.retainedBoundaryShoreStepEmbedding f α p k.val (i₀ d) := by simp [e]
  have hRetainEnd (d : Fin m₀) (flag : Bool) :
      materialShoreEndpoint fineLift (e (Sum.inl d),flag) =
        materialShoreEndpointAt R₁ (F.retainedBoundaryShoreStepEmbedding f α p k.val (i₀ d),flag) := by
    change materialShoreEndpointAt R₁ (i₁ (e (Sum.inl d)),flag) = _
    rw [hRetain]
  have hNever (d : Fin m₀) (ha' : old d ≠ a) (hb' : old d ≠ b)
      (heq : materialShoreEndpoint oldLift (d,!start₀ d) =
        materialShoreEndpoint oldLift (old d,start₀ (old d))) :
      materialShoreEndpoint fineLift (e (Sum.inl d),!start₀ d) =
        materialShoreEndpoint fineLift (e (Sum.inl (old d)),start₀ (old d)) := by
    let v := materialShoreEndpointAt R₀ (i₀ d,!start₀ d)
    have hv : v = H₀ (slitBoundaryCorner old (old d)) := by
      change materialShoreEndpoint oldLift (d,!start₀ d) = _
      rw [← slitBoundaryPoint_end,hH₀]
      change materialShoreEndpointAt R₀ (i₀ d,!start₀ d) = _
      cases start₀ d <;> simp [slitDirectedEdgePath,materialShoreEndpointAt] <;> rfl
    have hNot₀ : v ≠ v₀ := by
      intro he
      exact ha' ((H₀.injective.comp (slitBoundaryCorner_injective old))
        (hv.symm.trans (he.trans ((hAt₀ false).symm.trans ha.symm))))
    have hNot₁ : v ≠ v₁ := by
      intro he
      exact hb' ((H₀.injective.comp (slitBoundaryCorner_injective old))
        (hv.symm.trans (he.trans ((hAt₁ false).symm.trans hb.symm))))
    let u : port := (i₀ d,!start₀ d)
    let w : port := (i₀ (old d),start₀ (old d))
    have he : materialShoreEndpointAt R₀ u = materialShoreEndpointAt R₀ w := heq
    change materialShoreEndpointAt R₁ (i₁ (e (Sum.inl d)),!start₀ d) =
      materialShoreEndpointAt R₁ (i₁ (e (Sum.inl (old d))),start₀ (old d))
    rw [hRetain,hRetain]
    change materialShoreEndpointAt R₁ (carry u) = materialShoreEndpointAt R₁ (carry w)
    by_cases hCut : v.val.project.val ∈ F.path ⟨f,k⟩ '' (I : Set ℝ)
    · rcases F.oldBoundary_project_eq_tip_of_mem_newSlit f hU k v hCut with hx | hx
      · exact (hPersist₀ u w hx hNot₀).mp he
      · exact (hPersist₁ u w hx hNot₁).mp he
    · exact (F.retainedBoundaryEndpoint_step_eq_iff_of_away f α data k L hRead hLiftAB
        hLocal₀ hLocal₁ P₀ P₁ hP₀ hP₁ u w hCut).mpr he
  have hLeft (s : Bool) : shore (left s) 0 = materialShoreEndpoint fineLift
      (if s then (e (Sum.inl a),start₀ a) else (e (Sum.inl (old.symm a)),!start₀ (old.symm a))) := by
    have hNew := hNew₀ (left s)
    rw [hleft] at hNew
    cases s
    · exact (hEnds (left false) ⟨0,hl false⟩ terminal rfl hTerminal).1.trans
        (hNew.symm.trans (hRetainEnd (old.symm a) (!start₀ (old.symm a))).symm)
    · exact (hEnds (left true) ⟨0,hl false⟩ terminal rfl hTerminal).1.trans
        (hNew.symm.trans (hRetainEnd a (start₀ a)).symm)
  have hRight (s : Bool) : shore (right s) 1 = materialShoreEndpoint fineLift
      (if s then (e (Sum.inl b),start₀ b) else (e (Sum.inl (old.symm b)),!start₀ (old.symm b))) := by
    have hNew := hNew₁ (right s)
    rw [hright] at hNew
    have hCell : materialSubdivisionCellIndex true (⟨0,hl false⟩ : Fin N₀) = terminal := by
      apply Fin.ext
      simp [materialSubdivisionCellIndex,Fin.val_rev,terminal]
    change materialShoreEndpointAt R₁ _ = R₁
      (F.newSlitRetainedBoundaryShore f α p k (right s)
        (materialSubdivisionCellIndex true ⟨0,hl false⟩)) 1 at hNew
    rw [hCell] at hNew
    cases s
    · exact (hEnds (right false) ⟨0,hl false⟩ terminal rfl hTerminal).2.trans
        (hNew.symm.trans (hRetainEnd (old.symm b) (!start₀ (old.symm b))).symm)
    · exact (hEnds (right true) ⟨0,hl false⟩ terminal rfl hTerminal).2.trans
        (hNew.symm.trans (hRetainEnd b (start₀ b)).symm)
  let rev := decide (right false = left false)
  let q := if rev then slitBoundaryCycleReverse old b else old
  let f₀ := if rev then slitBoundaryCycleReverseStart old b start₀ else start₀
  let b' := if rev then old.symm b else b
  let labels := (materialSpliceOrientedFineLabels (D := Fin m₀) lengths left).trans e
  obtain ⟨hq,J₀,J₁,cycles,hJ₀,hCorner,hJ₁,hCycle⟩ :=
    exists_materialRefinedSplice_of_endpoint_tables old hab start₀ oldLift H₀ hH₀ lengths hl e fineLift
      shore left right hFirst hLast hInternal hNever hLeft hRight start₁ fine H₁ hH₁
  have hCorner₀ : J₀ (slitBoundaryCorner q a) = H₀ (slitBoundaryCorner old a) := by
    have hBA : ¬old.SameCycle b a := fun h ↦ hab h.symm
    simpa [hBA] using hCorner a
  have hCorner₁ : J₀ (slitBoundaryCorner q b') = H₀ (slitBoundaryCorner old b) := by
    by_cases hrev : right false = left false <;>
      simpa [b', rev, hrev, Equiv.Perm.SameCycle.refl] using hCorner b
  refine ⟨q,a,b',hl,labels,J₀,J₁,cycles,?_,?_,hq,?_,hCycle⟩
  · rw [hCorner₀,ha₀]
  · rw [hCorner₁,hb₁]
  · intro d
    change (J₁ (slitBoundaryPoint _ (labels (Sum.inl d)) 0)).val.project.val =
      (J₀ (slitBoundaryPoint q d 0)).val.project.val
    rw [hJ₀,hJ₁]
    have hFine : i₁ (labels (Sum.inl d)) = F.retainedBoundaryShoreStepEmbedding f α p k.val (i₀ d) :=
      hRetain d
    have h0 := F.retainedBoundaryShoreLift_project f (fun _ ↦ k.val) α data P₀ (fun s : F.RefinedBoundaryOpenShore α p f ↦ Sigma.fst s) L hRead (i₀ d)
      (if f₀ d then 1 else 0)
    have h1 := F.retainedBoundaryShoreLift_project f (fun _ ↦ k.val+1) α data P₁ (fun s : F.RefinedBoundaryOpenShore α p f ↦ Sigma.fst s) L hRead
      (F.retainedBoundaryShoreStepEmbedding f α p k.val (i₀ d)) (if f₀ d then 1 else 0)
    have he := h1.trans h0.symm
    change (R₁ (i₁ (labels (Sum.inl d))) (if f₀ d then unitInterval.symm 0 else 0)).val.project.val =
      (R₀ (i₀ d) (if f₀ d then unitInterval.symm 0 else 0)).val.project.val
    rw [hFine,unitInterval.symm_zero]
    exact he

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
