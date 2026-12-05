module

public import LeanGeometry.Ilmanen1995.PlanarCrosscutPrefixComponentCount
public import LeanGeometry.Ilmanen1995.SlitBoundaryCycleSplice

/-! # Complement labels before and after a boundary splice -/

namespace LeanGeometry.Ilmanen1995

open Function Set

/-- The orbit labels of the candidate boundary splice respect the exact
quotient of the physical closed complement. Injectivity or surjectivity of
the old labelling is inherited by the candidate's labelling. -/
public theorem ProperPlanarCrosscut.exists_splice_complement_labels
    {P : Set ℂ} {x y : ℂ} (cut : ProperPlanarCrosscut P x y) (hP : IsOpen P)
    [Finite (ConnectedComponents ↥Pᶜ)] {D : Type*} [Finite D]
    (next : Equiv.Perm D) (a b : D) (π : EdgeSideOrbit next → ConnectedComponents ↥Pᶜ)
    (l r : ↥Pᶜ) (hl : l.val = x) (hr : r.val = y)
    (ha : π (edgeSideOrbitOf next a) = ConnectedComponents.mk l)
    (hb : π (edgeSideOrbitOf next b) = ConnectedComponents.mk r) :
    let splice := slitBoundaryCycleSplice next a b
    ¬next.SameCycle a b ∧
      ∃ σ : EdgeSideOrbit splice → ConnectedComponents ↥(P \ segment ℝ x y)ᶜ,
        (∀ z, σ (edgeSideOrbitOf splice z) = complementComponentAfterCrosscut P x y
          (π (edgeSideOrbitOf next (slitBoundarySpliceAnchor a z)))) ∧
        (Surjective π → Surjective σ) ∧ (Injective π → Injective σ) := by
  intro splice
  let left := ConnectedComponents.mk l
  let right := ConnectedComponents.mk r
  let m := complementComponentAfterCrosscut P x y
  obtain ⟨hNe,hSurj,hRel⟩ := cut.complement_component_quotient hP
  have hLeft : l = ⟨x, fun h ↦ cut.left_frontier.2 (hP.interior_eq.symm ▸ h)⟩ := Subtype.ext hl
  have hRight : r = ⟨y, fun h ↦ cut.right_frontier.2 (hP.interior_eq.symm ▸ h)⟩ := Subtype.ext hr
  have hLR : left ≠ right := by simpa only [left,right,hLeft,hRight] using hNe
  have hMatch (c d : ConnectedComponents ↥Pᶜ) : m c = m d ↔
      c = d ∨ (c = left ∧ d = right) ∨ (c = right ∧ d = left) := by
    simpa only [left,right,hLeft,hRight] using hRel c d
  have hab : ¬next.SameCycle a b := fun h ↦ hLR
    (ha.symm.trans ((congrArg π (Quotient.sound h)).trans hb))
  let label (z : D ⊕ Bool) := π (edgeSideOrbitOf next (slitBoundarySpliceAnchor a z))
  have hGood {z w : D ⊕ Bool} (h : splice.SameCycle z w) : m (label z) = m (label w) := by
    rcases (slitBoundaryCycleSplice_sameCycle_iff next hab z w).mp h with h | ⟨hz,hw⟩
    · exact congrArg (m ∘ π) (Quotient.sound h)
    · have hz' : label z = left ∨ label z = right := hz.elim
        (fun h' ↦ Or.inl ((congrArg π (Quotient.sound h')).trans ha))
        (fun h' ↦ Or.inr ((congrArg π (Quotient.sound h')).trans hb))
      have hw' : label w = left ∨ label w = right := hw.elim
        (fun h' ↦ Or.inl ((congrArg π (Quotient.sound h')).trans ha))
        (fun h' ↦ Or.inr ((congrArg π (Quotient.sound h')).trans hb))
      apply (hMatch _ _).mpr
      rcases hz' with hz' | hz' <;> rcases hw' with hw' | hw'
      · exact Or.inl (hz'.trans hw'.symm)
      · exact Or.inr (Or.inl ⟨hz',hw'⟩)
      · exact Or.inr (Or.inr ⟨hz',hw'⟩)
      · exact Or.inl (hz'.trans hw'.symm)
  let σ : EdgeSideOrbit splice → ConnectedComponents ↥(P \ segment ℝ x y)ᶜ :=
    Quotient.lift (m ∘ label) (fun _ _ h ↦ hGood h)
  refine ⟨hab,σ,fun _ ↦ rfl,?_,?_⟩
  · intro hπ c
    obtain ⟨d,rfl⟩ := hSurj c
    obtain ⟨k,rfl⟩ := hπ d
    obtain ⟨t,rfl⟩ := Quotient.exists_rep k
    exact ⟨edgeSideOrbitOf splice (Sum.inl t),rfl⟩
  · intro hπ c d h
    obtain ⟨z,rfl⟩ := Quotient.exists_rep c
    obtain ⟨w,rfl⟩ := Quotient.exists_rep d
    apply Quotient.sound
    apply (slitBoundaryCycleSplice_sameCycle_iff next hab z w).mpr
    rcases (hMatch (label z) (label w)).mp h with he | ⟨hz,hw⟩ | ⟨hz,hw⟩
    · exact Or.inl (Quotient.exact (hπ he))
    · exact Or.inr ⟨Or.inl (Quotient.exact (hπ (hz.trans ha.symm))),
        Or.inr (Quotient.exact (hπ (hw.trans hb.symm)))⟩
    · exact Or.inr ⟨Or.inr (Quotient.exact (hπ (hz.trans hb.symm))),
        Or.inl (Quotient.exact (hπ (hw.trans ha.symm)))⟩

/-- For a given occurrence homeomorphism of the old material face, two
corners over the ends of a proper cut lie on different old cycles. The
candidate splice then has a map to the real new complement, using the
old corners' literal chart positions. -/
public theorem ProperPlanarCrosscut.exists_chart_boundary_splice_complement_labels
    {M D : Type*} [TopologicalSpace M] [TopologicalSpace D] [DiscreteTopology D] [Finite D]
    {A : Set M} (e : OpenPartialHomeomorph M ℂ) (hA : IsOpen A)
    (hS : closure A ⊆ e.source) (hK : IsCompact (closure A))
    [Finite (ConnectedComponents ↥(e '' A)ᶜ)]
    (next : Equiv.Perm D) (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A))
    (a b : D)
    (cut : ProperPlanarCrosscut (e '' A) (e (H (slitBoundaryCorner next a)).val.project.val)
      (e (H (slitBoundaryCorner next b)).val.project.val)) :
    let P := e '' A
    let x := e (H (slitBoundaryCorner next a)).val.project.val
    let y := e (H (slitBoundaryCorner next b)).val.project.val
    let splice := slitBoundaryCycleSplice next a b
    let π := slitBoundaryCycleComplementComponent e hA hS hK next H
    ¬next.SameCycle a b ∧
      ∃ σ : EdgeSideOrbit splice → ConnectedComponents ↥(P \ segment ℝ x y)ᶜ,
        (∀ z, σ (edgeSideOrbitOf splice z) = complementComponentAfterCrosscut P x y
          (π (edgeSideOrbitOf next (slitBoundarySpliceAnchor a z)))) ∧
        (Surjective π → Surjective σ) ∧ (Injective π → Injective σ) := by
  intro P x y splice π
  have hP : IsOpen P := e.isOpen_image_of_subset_source hA (subset_closure.trans hS)
  let q := MaterialCutOpen.chartBoundaryComplementPoint e hA hS hK ∘ H
  exact cut.exists_splice_complement_labels hP next a b π
    (q (slitBoundaryCorner next a)) (q (slitBoundaryCorner next b)) rfl rfl
    (slitBoundaryCycleComplementComponent_apply e hA hS hK next H (slitBoundaryCorner next a))
    (slitBoundaryCycleComplementComponent_apply e hA hS hK next H (slitBoundaryCorner next b))

open Topology

/-- For a specified cut in the regular-ball construction, an occurrence
parametrization of its true pre-cut face and two actual corners over its
ends suffice to identify the two distinct cycles to be spliced. No
complement count or distinct-cycle hypothesis on the corners is needed. -/
public theorem RegularBallCoordinateArrangement.exists_actual_cut_prefix_splice_complement_labels
    {M E D : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ × ℝ) M]
    [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace D] [DiscreteTopology D] [Finite D]
    {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
    (R : RegularBallCoordinateArrangement S y r) (hr : 0 ≤ r) :
    let U := S.position ⁻¹' Metric.ball y r \ R.graph
    ∀ (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (k : Fin (F.cuts f).length),
      let C := connectedComponentIn U (F.representative f).val
      let A := C \ ⋃ d : {d : Fin (F.cuts f).length // d.val < k.val}, F.path ⟨f,d.val⟩ '' unitInterval
      let e := F.chart f
      let P := e '' A
      let x := ((F.cuts f)[k.val]).1
      let y := ((F.cuts f)[k.val]).2
      ∀ (next : Equiv.Perm D) (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A)) (a b : D),
        e (H (slitBoundaryCorner next a)).val.project.val = x →
        e (H (slitBoundaryCorner next b)).val.project.val = y →
        ∃ (hA : IsOpen A) (hS : closure A ⊆ e.source) (hK : IsCompact (closure A)),
          let splice := slitBoundaryCycleSplice next a b
          let π := slitBoundaryCycleComplementComponent e hA hS hK next H
          ¬next.SameCycle a b ∧
            ∃ σ : EdgeSideOrbit splice → ConnectedComponents ↥(P \ segment ℝ x y)ᶜ,
              (∀ z, σ (edgeSideOrbitOf splice z) = complementComponentAfterCrosscut P x y
                (π (edgeSideOrbitOf next (slitBoundarySpliceAnchor a z)))) ∧
              (Surjective π → Surjective σ) ∧ (Injective π → Injective σ) := by
  intro U F f k C A e P x z next H a b hLeft hRight
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (ℝ × ℝ) M
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff R.isClosed_graph
  have hC : IsCompact (closure C) := by
    have hClosed : IsClosed (S.position ⁻¹' Metric.closedBall y r) :=
      Metric.isClosed_closedBall.preimage S.proper.continuous
    have hSub : C ⊆ S.position ⁻¹' Metric.closedBall y r :=
      (connectedComponentIn_subset _ _).trans (sdiff_subset.trans (preimage_mono Metric.ball_subset_closedBall))
    exact (S.proper.isCompact_preimage (isCompact_closedBall _ _)).of_isClosed_subset
      isClosed_closure (hClosed.closure_subset_iff.mpr hSub)
  obtain ⟨hA,hK,hS,_⟩ := F.chart_image_frontier_materialCutPrefix f hU hC k.val
  have hP : P = planarCrosscutDomain (e '' C) ((F.cuts f).take k.val) :=
    F.chart_image_materialCutPrefix f k.val
  have hEq : (F.cuts f).take k.val ++ (x,z) :: (F.cuts f).drop (k.val+1) = F.cuts f := by
    calc
      _ = (F.cuts f).take k.val ++ (F.cuts f).drop k.val :=
        congrArg ((F.cuts f).take k.val ++ ·) (List.drop_eq_getElem_cons k.isLt).symm
      _ = F.cuts f := List.take_append_drop _ _
  have hChain : ProperPlanarCrosscutChain (e '' C)
      ((F.cuts f).take k.val ++ (x,z) :: (F.cuts f).drop (k.val+1)) := hEq.symm ▸ F.chain f
  have hCut : ProperPlanarCrosscut P x z := hP.symm ▸ hChain.at_step
  let : Finite (ConnectedComponents ↥Pᶜ) := hP.symm ▸
    ((R.complement_components_at_cut_prefix hr F f).2 k.val k.isLt.le).1
  refine ⟨hA,hS,hK,?_⟩
  have hOpen : IsOpen P := e.isOpen_image_of_subset_source hA (subset_closure.trans hS)
  let q := MaterialCutOpen.chartBoundaryComplementPoint e hA hS hK ∘ H
  exact hCut.exists_splice_complement_labels hOpen next a b _
    (q (slitBoundaryCorner next a)) (q (slitBoundaryCorner next b)) hLeft hRight
    (slitBoundaryCycleComplementComponent_apply e hA hS hK next H (slitBoundaryCorner next a))
    (slitBoundaryCycleComplementComponent_apply e hA hS hK next H (slitBoundaryCorner next b))

end LeanGeometry.Ilmanen1995
