module

public import LeanGeometry.Ilmanen1995.NativeLocalProjectionChart
public import LeanGeometry.Ilmanen1995.OpenPatchProjectionCover
public import LeanGeometry.Ilmanen1995.ProjectedRegularSphereNull
public import LeanGeometry.Ilmanen1995.SequentialClippedGaussCuts
import Mathlib.Topology.Connected.LocallyConnected

/-! # Projection coverings of the finite Gauss complement patches -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace

local notation "Plane" => ℝ × ℝ

variable {M E P : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The projected base with the covering disks of the Gauss seams and the
actual projected image of the entire material clipping sphere removed. -/
@[expose] public def ProperImmersedSurfaceSlice.projectionBaseOffSeamsAndSphere
    (S : ProperImmersedSurfaceSlice M E) (π : E →L[ℝ] P) (y : E) (s : ℝ)
    {ι : Type*} (t : Finset ι) (p : ι → P) (d : ι → ℝ) : Set P :=
  ((⋃ k ∈ t, Metric.closedBall (p k) (d k)) ∪
    ((π ∘ S.position) '' (S.position ⁻¹' Metric.sphere y s)))ᶜ

namespace ProperImmersedSurfaceSlice

/-- For a nonsingular projection on a clipped open patch, deleting the
projected sphere separately from the disks covering the clipped seams
gives a proper finite covering of the actual material preimage. Every
connected base branch has constant (possibly zero) material sheet count. -/
public theorem proper_finite_projection_cover_of_clipped_patch
    (S : ProperImmersedSurfaceSlice M E) (π : E →L[ℝ] P) (hDim : Module.finrank ℝ P = 2)
    {U : Set M} (hU : IsOpen U) (y : E) (s : ℝ)
    (hBall : U ⊆ S.position ⁻¹' Metric.ball y s)
    {A : Set M} (hFrontier : frontier U ⊆ (S.position ⁻¹' Metric.sphere y s) ∪ A)
    {ι : Type*} (t : Finset ι) (p : ι → P) (d : ι → ℝ)
    (hDisks : (π ∘ S.position) '' ((S.position ⁻¹' Metric.closedBall y s) ∩ A) ⊆
      ⋃ k ∈ t, Metric.closedBall (p k) (d k))
    (hReg : ∀ i z, z ∈ U → z ∈ (S.charts i).source →
      Injective (fderiv ℝ (π ∘ (S.position ∘ S.inverse i)) (S.charts i z))) :
    let g := π ∘ S.position
    let B := S.projectionBaseOffSeamsAndSphere π y s t p d
    IsOpen B ∧ IsCompact (g '' (S.position ⁻¹' Metric.sphere y s)) ∧
    IsProperMap (B.restrictPreimage (U.domRestrict g)) ∧ IsCoveringMapOn (U.domRestrict g) B ∧
    (∀ V : Set P, IsOpen V → V ⊆ B → ∀ x ∈ U, g x ∈ V → ∀ i, x ∈ (S.charts i).source →
      ∃ e : OpenPartialHomeomorph M P, x ∈ e.source ∧ e.source ⊆ U ∩ (S.charts i).source ∧
        e.target ⊆ V ∧ EqOn e g e.source ∧
        ContDiffOn ℝ 2 (S.charts i ∘ e.symm) e.target ∧
        ContDiffOn ℝ 2 (S.position ∘ e.symm) e.target) ∧
    ∀ w ∈ B, let D := connectedComponentIn B w
      IsOpen D ∧ IsProperMap (D.restrictPreimage (U.domRestrict g)) ∧
        IsCoveringMapOn (U.domRestrict g) D ∧
        ∃ n : ℕ,
          (∀ v ∈ D, (U ∩ g ⁻¹' {v}).Finite ∧ Nat.card ↥(U ∩ g ⁻¹' {v}) = n) ∧
          (0 < n ↔ ∃ x ∈ U, g x ∈ D) ∧
          (0 < n → D ⊆ g '' U) := by
  intro g B
  have hg : Continuous g := π.continuous.comp S.proper.continuous
  have hSphere : IsCompact (g '' (S.position ⁻¹' Metric.sphere y s)) :=
    (S.proper.isCompact_preimage (isCompact_sphere y s)).image hg
  have hDiskClosed : IsClosed (⋃ k ∈ t, Metric.closedBall (p k) (d k)) :=
    isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall
  have hB : IsOpen B := (hDiskClosed.union hSphere.isClosed).isOpen_compl
  have hCl : closure U ⊆ S.position ⁻¹' Metric.closedBall y s :=
    closure_minimal (hBall.trans (preimage_mono Metric.ball_subset_closedBall))
      (Metric.isClosed_closedBall.preimage S.proper.continuous)
  have hK : IsCompact (closure U) :=
    (S.proper.isCompact_preimage (isCompact_closedBall y s)).of_isClosed_subset isClosed_closure hCl
  have hAvoid : Disjoint (g '' frontier U) B := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ hxB
    rcases hFrontier hx with hS | hA
    · exact hxB (Or.inr (mem_image_of_mem _ hS))
    · exact hxB (Or.inl (hDisks (mem_image_of_mem _ ⟨hCl hx.1,hA⟩)))
  have hLocal : IsLocalHomeomorphOn g U := by
    apply IsLocalHomeomorphOn.mk
    intro x hx
    obtain ⟨i,hi⟩ := S.cover x
    obtain ⟨e,hex,_,_,heq,_,_⟩ :=
      S.exists_local_C2_projection_chart π hDim hU (B := univ) isOpen_univ
        hx (mem_univ _) hi (hReg i x hx hi)
    exact ⟨e,hex,heq.symm⟩
  obtain ⟨hProper,hCov,hFinite⟩ :=
    proper_and_finite_covering_of_open_patch_avoids_frontier hg hU hK hB hAvoid hLocal
  refine ⟨hB,hSphere,hProper,hCov,?_,?_⟩
  · intro V hV _ x hx hxV i hi
    exact S.exists_local_C2_projection_chart π hDim hU hV hx hxV hi (hReg i x hx hi)
  · intro w hw D
    have hDB : D ⊆ B := connectedComponentIn_subset B w
    have hD : IsOpen D := hB.connectedComponentIn
    obtain ⟨hpD,hcD,_⟩ :=
      proper_and_finite_covering_of_open_patch_avoids_frontier hg hU hK hD
        (hAvoid.mono_right hDB) hLocal
    exact ⟨hD,hpD,hcD,exists_const_card_open_patch_fiber_of_covering hCov hFinite hDB
      isPreconnected_connectedComponentIn ⟨w,mem_connectedComponentIn hw⟩⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
