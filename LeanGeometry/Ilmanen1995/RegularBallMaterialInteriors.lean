module

public import LeanGeometry.Ilmanen1995.RegularBallTriangleVertices
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import LeanGeometry.Ilmanen1995.MaterialCutOpenInterior

/-! # The open material interiors of the actual indexed triangles -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set Topology
open scoped ContDiff unitInterval

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

variable {M E A : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

omit [T2Space M] in
/-- The material image of a triangle interior is open, by full rank of
its actual smooth parameter map and the material atlas. -/
public theorem IndexedRegularBallCut.isOpen_materialFace_image_interior (i : C.Triangle) :
    IsOpen (C.materialFace i '' interior Δ) := by
  let q := C.coordinates i
  let a := S.charts (C.idx i.1)
  have hIn : q '' interior Δ ⊆ a.target :=
    image_subset_iff.mpr ((C.in_target i.1 i.2).mono_left interior_subset)
  have hOpen : IsOpen (q '' interior Δ) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨z,hz,rfl⟩
    let L := fderiv ℝ q z
    have hL : Injective L := (C.pieces i.1).rank i.2 z (interior_subset hz)
    let B : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.ofBijective L
      (LinearMap.ker_eq_bot.mpr hL)
      (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hL))
    have hD : HasStrictFDerivAt q (B : Plane →L[ℝ] Plane) z :=
      (((C.pieces i.1).smooth i.2).contDiffAt.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).hasStrictFDerivAt_fderiv one_ne_zero
    rw [← hD.map_nhds_eq_of_equiv,Filter.mem_map]
    exact mem_of_superset (isOpen_interior.mem_nhds hz) (fun u hu ↦ mem_image_of_mem q hu)
  change IsOpen ((S.inverse (C.idx i.1) ∘ q) '' interior Δ)
  have hEq : EqOn (S.inverse (C.idx i.1)) a.symm (q '' interior Δ) :=
    fun _ hz ↦ S.inverse_eq _ (hIn hz)
  rw [image_comp (S.inverse (C.idx i.1)) q (interior Δ),hEq.image_eq]
  exact a.isOpen_image_symm_of_subset_target hOpen hIn

omit [T2Space M] in
/-- The physical interior of any of the actual triangles lies in the
closure of its own final cut-open face. -/
public theorem IndexedRegularBallCut.materialFace_subset_closure (i : C.Triangle) :
    C.materialFace i '' Δ ⊆ closure (F.finalFace i.1) := by
  rintro x ⟨z,hz,rfl⟩
  change S.inverse (C.idx i.1) ((C.pieces i.1).chart i.2 z) ∈ _
  rw [C.material i.1 i.2 ⟨z,hz⟩]
  exact ((C.pieces i.1).lift i.2 ⟨z,hz⟩).project.property

omit [T2Space M] in
/-- Disjointness of the actual interiors can be checked separately
in each cut-open face. Any open overlap after projecting contains
a material point of the original open face, whose lift is unique.
Different original faces already have disjoint projected interiors. -/
public theorem IndexedRegularBallCut.disjoint_materialInteriors_of_lifted_interiors
    (hLift : ∀ f, Pairwise (Disjoint on fun i ↦
      (C.pieces f).lift i '' {z : Δ | z.val ∈ interior Δ})) :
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
    have hFiber (p : MaterialCutOpen (F.finalFace f)) (hp : p.project.val = z) :
        p = MaterialCutOpen.ofInterior (hOpen f) ⟨z,hzi⟩ := by
      have hm : p ∈ MaterialCutOpen.ofInterior (hOpen f) '' ({⟨z,hzi⟩} : Set (F.finalFace f)) := by
        rw [MaterialCutOpen.ofInterior_image_eq_preimage (hOpen f)]
        exact ⟨⟨z,hzi⟩,by simp,hp.symm⟩
      simpa using hm
    have he := (hFiber (lift i u') huP).trans (hFiber (lift j v') hvP).symm
    have hne : i ≠ j := fun h ↦ hij (congrArg (Sigma.mk f) h)
    exact disjoint_left.mp (hLift f hne)
      (mem_image_of_mem _ (show u' ∈ {z : Δ | z.val ∈ interior Δ} from hu))
      ⟨v',hv,he.symm⟩
  · have hzCl := C.materialFace_subset_closure j (image_mono interior_subset hzV.2)
    exact (F.inter_closure_finalFace_subset_compl hf ⟨subset_closure hzi,hzCl⟩)
      (connectedComponentIn_subset _ _ hzi.1)

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
