module

public import LeanGeometry.Ilmanen1995.CutOpenCollarMaterialFace
public import LeanGeometry.Ilmanen1995.SlitBoundaryCircle

/-! # The planar image of an actual inward embedding -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology
open scoped unitInterval

/-- After an inward embedding, projection is a closed embedding of the
whole compact space. The original projection need only be one-to-one
on the actual open material portion. -/
public theorem isClosedEmbedding_project_after_inward
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
    {V : Set X} {p : X → Y} (hp : Continuous p) (hpI : InjOn p V)
    {f : X → X} (hf : Continuous f) (hfI : Injective f) (hfV : range f ⊆ V) :
    IsClosedEmbedding (p ∘ f) :=
  (hp.comp hf).isClosedEmbedding fun _ _ h ↦ hfI (hpI (hfV (mem_range_self _)) (hfV (mem_range_self _)) h)

/-- Each genuine occurrence orbit, transported through the given inward
embedding, is its own embedded circle with the original cyclic interval
parameters. The different orbits have disjoint planar images. -/
public theorem exists_inward_projected_occurrence_circles
    {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
    [Finite D] [TopologicalSpace D] [DiscreteTopology D] (next : Equiv.Perm D)
    {V : Set X} {p : X → Y} (hp : Continuous p) (hpI : InjOn p V)
    {f : X → X} (hf : Continuous f) (hfI : Injective f) (hfV : range f ⊆ V)
    (H : SlitBoundaryOccurrence next → X) (hH : Continuous H) (hHI : Injective H) :
    let q := p ∘ f
    let contour (c : EdgeSideOrbit next) := (q ∘ H) '' {w | slitBoundaryCycle next w = c}
    IsClosedEmbedding q ∧
    Pairwise (fun c d ↦ Disjoint (contour c) (contour d)) ∧
    ∀ c : EdgeSideOrbit next,
      ∃ n : ℕ, 0 < n ∧ ∃ labels : Fin n ≃ {d // edgeSideOrbitOf next d = c},
        ∃ γ : AddCircle (n : ℝ) → Y, IsClosedEmbedding γ ∧ range γ = contour c ∧
          (∀ i, (labels (finRotate n i)).val = next (labels i).val) ∧
          ∀ i (t : I), γ (((i.val : ℝ) + t.val : ℝ) : AddCircle (n : ℝ)) =
            q (H (slitBoundaryPoint next (labels i).val t)) := by
  intro q contour
  have hq := isClosedEmbedding_project_after_inward hp hpI hf hfI hfV
  have hqi : Injective q := hq.injective
  refine ⟨hq,?_,?_⟩
  · intro c d hcd
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have h : y = x := hHI (hqi he)
    exact hcd (hx.symm.trans (h ▸ hy))
  · intro c
    obtain ⟨n,hn,labels,h,hnext,hread⟩ := exists_slitBoundary_cycle_homeomorph_addCircle next c
    let : Fact (0 < (n : ℝ)) := ⟨by exact_mod_cast hn⟩
    let γ (s : AddCircle (n : ℝ)) := q (H (h.symm s).val)
    have hγ : Continuous γ :=
      hq.continuous.comp (hH.comp (continuous_subtype_val.comp h.symm.continuous))
    have hγI : Injective γ :=
      hqi.comp (hHI.comp (Subtype.val_injective.comp h.symm.injective))
    refine ⟨n,hn,labels,γ,hγ.isClosedEmbedding hγI,?_,hnext,?_⟩
    · ext y
      constructor
      · rintro ⟨s,rfl⟩
        exact ⟨(h.symm s).val,(h.symm s).property,rfl⟩
      · rintro ⟨s,hs,rfl⟩
        refine ⟨h ⟨s,hs⟩,?_⟩
        change q (H (h.symm (h ⟨s,hs⟩)).val) = q (H s)
        rw [h.symm_apply_apply]
    · intro i t
      rw [← hread i t]
      change q (H (h.symm (h ⟨slitBoundaryPoint next (labels i).val t,(labels i).property⟩)).val) = _
      rw [h.symm_apply_apply]

namespace MaterialFaceSlitFamily

variable {M D : Type*} [TopologicalSpace M] [LocallyConnectedSpace M]
  [Finite D] [TopologicalSpace D] [DiscreteTopology D]
  {U : Set M} (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U)

local notation "A" => MaterialFaceSlitFamily.finalFace F f

/-- The genuine cut-open face and all of its normalized boundary cycles
embed in the actual original planar chart after a continuous injective
inward push. This does not require a globally parametrized collar. -/
public theorem exists_native_inward_projected_contours
    (hA : IsOpen A) [CompactSpace (MaterialCutOpen A)]
    (next : Equiv.Perm D)
    (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A))
    (push : MaterialCutOpen A → MaterialCutOpen A) (hp : Continuous push) (hi : Injective push)
    (hIn : ∀ x, (push x).project.val ∈ A) :
    let q (x : MaterialCutOpen A) := F.chart f (push x).project.val
    let cont (c : EdgeSideOrbit next) := (fun w ↦ q (H w).val) '' {w | slitBoundaryCycle next w = c}
    IsClosedEmbedding q ∧ range q ⊆ (F.chart f) '' A ∧
    (∃ E : MaterialCutOpen A ≃ₜ ↥(range q), ∀ x, (E x).val = q x) ∧
    Pairwise (fun c d ↦ Disjoint (cont c) (cont d)) ∧
    ∀ c : EdgeSideOrbit next,
      ∃ n : ℕ, 0 < n ∧ ∃ labels : Fin n ≃ {d // edgeSideOrbitOf next d = c},
        ∃ γ : AddCircle (n : ℝ) → ℂ, IsClosedEmbedding γ ∧ range γ = cont c ∧
          (∀ i, (labels (finRotate n i)).val = next (labels i).val) ∧
          ∀ i (t : I), γ (((i.val : ℝ) + t.val : ℝ) : AddCircle (n : ℝ)) =
            q (H (slitBoundaryPoint next (labels i).val t)).val := by
  intro q cont
  let e := F.chart f
  let p (x : MaterialCutOpen A) := e x.project.val
  let V : Set (MaterialCutOpen A) := {x | x.project.val ∈ A}
  have hSource : closure A ⊆ e.source :=
    (closure_mono (sdiff_subset : A ⊆ connectedComponentIn U (F.representative f).val)).trans
      (F.closure_source f)
  have hP : Continuous p := e.continuousOn.comp_continuous
    (continuous_subtype_val.comp MaterialCutOpen.continuous_project)
    (fun x ↦ hSource x.project.property)
  have hPI : InjOn p V := by
    intro x hx y hy hxy
    have he : x.project.val = y.project.val := e.injOn (hSource x.project.property)
      (hSource y.project.property) hxy
    have hxR : x ∈ range (MaterialCutOpen.ofInterior hA) := by rw [MaterialCutOpen.range_ofInterior]; exact hx
    have hyR : y ∈ range (MaterialCutOpen.ofInterior hA) := by rw [MaterialCutOpen.range_ofInterior]; exact hy
    obtain ⟨xx,hxx⟩ := hxR
    obtain ⟨yy,hyy⟩ := hyR
    have hEq : xx.val = yy.val := by
      rw [← hxx,← hyy] at he
      exact he
    exact hxx.symm.trans ((congrArg (MaterialCutOpen.ofInterior hA) (Subtype.ext hEq)).trans hyy)
  have hPush : range push ⊆ V := by rintro x ⟨w,rfl⟩; exact hIn w
  let H' := fun w ↦ (H w).val
  have hHc : Continuous H' := continuous_subtype_val.comp H.continuous
  have hHi : Injective H' := Subtype.val_injective.comp H.injective
  obtain ⟨hq,hDis,hContours⟩ :=
    exists_inward_projected_occurrence_circles next hP hPI hp hi hPush H' hHc hHi
  refine ⟨hq,?_,⟨hq.isEmbedding.toHomeomorph,fun _ ↦ rfl⟩,hDis,hContours⟩
  rintro y ⟨x,rfl⟩
  exact ⟨(push x).project.val,hIn x,rfl⟩

end MaterialFaceSlitFamily

end LeanGeometry.Ilmanen1995
