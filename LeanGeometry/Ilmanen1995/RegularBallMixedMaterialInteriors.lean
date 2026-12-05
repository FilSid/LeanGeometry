module

public import LeanGeometry.Ilmanen1995.RegularBallMaterialInteriors
import LeanGeometry.Ilmanen1995.MaterialCutOpenInterior

/-! # Transfer of both material interior certificates to the physical cut -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Set Function Topology
open scoped unitInterval

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

variable {M E A : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

omit [ChartedSpace Plane M] [MeasurableSpace M] in
private theorem cutOpen_eq_of_project_mem_face {V : Set M} [LocallyConnectedSpace M]
    (hV : IsOpen V) {x q : MaterialCutOpen V} (hx : x.project.val ∈ V)
    (he : x.project.val = q.project.val) : x = q := by
  let u : V := ⟨x.project.val,hx⟩
  have hUnique (p : MaterialCutOpen V) (hp : x.project.val = p.project.val) :
      p = MaterialCutOpen.ofInterior hV u := by
    have hm : p ∈ MaterialCutOpen.ofInterior hV '' ({u} : Set V) := by
      rw [MaterialCutOpen.ofInterior_image_eq_preimage hV]
      exact ⟨u,mem_singleton u,hp⟩
    simpa using hm
  exact (hUnique x rfl).trans (hUnique q he).symm

private theorem lifted_range_has_open_physical_preimage [LocallyConnectedSpace M]
    (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))
    (hF : IsOpen (F.finalFace f)) (i : (C.pieces f).Core ⊕ (d.Panel f × Fin 2))
    (x : MaterialCutOpen (F.finalFace f))
    (hX : x.project.val ∈ C.materialFace ⟨f,i⟩ '' interior Δ)
    (hx : x.project.val ∈ F.finalFace f) :
    x ∈ interior (range ((C.pieces f).lift i)) := by
  let U := C.materialFace ⟨f,i⟩ '' interior Δ
  let p (v : MaterialCutOpen (F.finalFace f)) := v.project.val
  let V := p ⁻¹' (U ∩ F.finalFace f)
  have hV : IsOpen V :=
    ((C.isOpen_materialFace_image_interior ⟨f,i⟩).inter hF).preimage
      (continuous_subtype_val.comp MaterialCutOpen.continuous_project)
  have hSub : V ⊆ range ((C.pieces f).lift i) := by
    rintro q ⟨⟨z,hz,hzQ⟩,hq⟩
    let z' : Δ := ⟨z,interior_subset hz⟩
    let q' := (C.pieces f).lift i z'
    have hProject : q.project.val = q'.project.val := hzQ.symm.trans (C.material f i z')
    exact ⟨z',(cutOpen_eq_of_project_mem_face hF hq hProject).symm⟩
  exact (interior_maximal hSub hV) ⟨hX,hx⟩

/-- A physical open overlap can be ruled out by either of two
cut-open certificates, separately for each pair. One may use the
images of the parameter interiors or the ambient interiors of the
lifted closed triangles. -/
public theorem IndexedRegularBallCut.disjoint_materialInteriors_of_mixed_lifted_interiors
    (hLift : ∀ f, Pairwise (fun i j ↦
      Disjoint (interior (range ((C.pieces f).lift i))) (interior (range ((C.pieces f).lift j))) ∨
      Disjoint ((C.pieces f).lift i '' {z : Δ | z.val ∈ interior Δ})
        ((C.pieces f).lift j '' {z : Δ | z.val ∈ interior Δ}))) :
    Pairwise (Disjoint on fun i ↦ C.materialFace i '' interior Δ) := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  have hU : IsOpen (S.position ⁻¹' Metric.ball y r \ D.graph) :=
    (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hOpen (f) : IsOpen (F.finalFace f) := by
    rw [← F.prefixFace_length f]
    exact F.isOpen_prefixFace f hU _
  intro i j hij
  apply disjoint_left.mpr
  intro x hxi hxj
  let V := (C.materialFace i '' interior Δ) ∩ (C.materialFace j '' interior Δ)
  have hV : IsOpen V := (C.isOpen_materialFace_image_interior i).inter
    (C.isOpen_materialFace_image_interior j)
  have hxC : x ∈ closure (F.finalFace i.1) :=
    C.materialFace_subset_closure i (image_mono interior_subset hxi)
  obtain ⟨z,hzV,hzi⟩ := mem_closure_iff.mp hxC V hV ⟨hxi,hxj⟩
  by_cases hf : i.1 = j.1
  · rcases i with ⟨f,i⟩
    rcases j with ⟨g,j⟩
    change f = g at hf
    subst g
    obtain ⟨u,hu,huZ⟩ := hzV.1
    obtain ⟨v,hv,hvZ⟩ := hzV.2
    let lift := (C.pieces f).lift
    let u' : Δ := ⟨u,interior_subset hu⟩
    let v' : Δ := ⟨v,interior_subset hv⟩
    have huP : (lift i u').project.val = z := (C.material f i u').symm.trans huZ
    have hvP : (lift j v').project.val = z := (C.material f j v').symm.trans hvZ
    have hOn : (lift i u').project.val ∈ F.finalFace f := huP.symm ▸ hzi
    have he := cutOpen_eq_of_project_mem_face (hOpen f) hOn (huP.trans hvP.symm)
    have hne : i ≠ j := fun h ↦ hij (congrArg (Sigma.mk f) h)
    rcases hLift f hne with hAmbient | hParam
    · exact disjoint_left.mp hAmbient
        (lifted_range_has_open_physical_preimage C f (hOpen f) i (lift i u') (huP.symm ▸ hzV.1) hOn)
        (lifted_range_has_open_physical_preimage C f (hOpen f) j (lift i u') (huP.symm ▸ hzV.2) hOn)
    · exact disjoint_left.mp hParam
        (mem_image_of_mem _ (show u' ∈ {z : Δ | z.val ∈ interior Δ} from hu))
        ⟨v',hv,he.symm⟩
  · have hzCl := C.materialFace_subset_closure j (image_mono interior_subset hzV.2)
    exact (F.inter_closure_finalFace_subset_compl hf ⟨subset_closure hzi,hzCl⟩)
      (connectedComponentIn_subset _ _ hzi.1)

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
