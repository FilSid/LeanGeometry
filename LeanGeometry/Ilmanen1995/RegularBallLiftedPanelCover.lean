module

public import LeanGeometry.Ilmanen1995.RegularBallPanelIncidences

/-! # A simultaneous cover by actual lifted regular collar triangles -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData

open Function Set Topology
open scoped ContDiff unitInterval

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

variable {M E : Type*} [TopologicalSpace M] [T2Space M] {U : Set M} {F : MaterialFaceSlitFamily U}
  {k : ℕ} {path : E → I → M} (d : RegularBallSharedChordData F k path)
  (f : ConnectedComponents ↥U)

/-- Choose all refined collar triangles on one actual cut face at the
same time. Their closed material images cover the actual annulus,
their outer edges read the physical subdivision, and the triangular
charts describe those very images under the original material chart. -/
public theorem exists_liftedPanelCover :
    let track := (d.C f).track
    ∃ chart : d.Panel f → Fin 2 → Plane → ℂ,
      ∃ lift : d.Panel f → Fin 2 → Δ → MaterialCutOpen (F.finalFace f),
      (∀ i j, ∃ V : Set Plane, IsOpen V ∧ Δ ⊆ V ∧
        ContDiffOn ℝ 2 (chart i j) V ∧ ∀ z ∈ Δ, Injective (fderiv ℝ (chart i j) z)) ∧
      (∀ i j, IsClosedEmbedding (lift i j)) ∧
      (∀ i j z, F.chart f (lift i j z).project.val = chart i j z.val) ∧
      (∀ i, (⋃ j, range (lift i j)) = materialAnnulusOver track.annulus (d.panelArc f i)) ∧
      (∀ t : I, ∀ i : d.Panel f,
        (lift i 1 (closedCoordinateTriangleSide 0 t)).project.val =
          d.outerChild ⟨f,(i.1,i.2.1)⟩ i.2.2 (unitInterval.symm t) ∧
        lift i 0 (closedCoordinateTriangleSide 1 t) =
          lift i 1 (closedCoordinateTriangleSide 1 (unitInterval.symm t))) ∧
      (⋃ i, ⋃ j, range (lift i j)) = range track.annulus ∧
      track.core ∪ (⋃ i, ⋃ j, range (lift i j)) = univ := by
  intro track
  have hLocal (i : d.Panel f) :
      ∃ chart : Fin 2 → Plane → ℂ, ∃ lift : Fin 2 → Δ → MaterialCutOpen (F.finalFace f),
        (∀ j, ∃ V : Set Plane, IsOpen V ∧ Δ ⊆ V ∧
          ContDiffOn ℝ 2 (chart j) V ∧ ∀ z ∈ Δ, Injective (fderiv ℝ (chart j) z)) ∧
        (∀ j, IsClosedEmbedding (lift j)) ∧
        (∀ j z, F.chart f (lift j z).project.val = chart j z.val) ∧
        (⋃ j, range (lift j)) = materialAnnulusOver track.annulus (d.panelArc f i) ∧
        ∀ t : I, (lift 1 (closedCoordinateTriangleSide 0 t)).project.val =
          d.outerChild ⟨f,(i.1,i.2.1)⟩ i.2.2 (unitInterval.symm t) ∧
          lift 0 (closedCoordinateTriangleSide 1 t) =
            lift 1 (closedCoordinateTriangleSide 1 (unitInterval.symm t)) := by
    obtain ⟨C,hSmooth,_,_,_,_,_,L,hEmbed,hCover,hProj,_,_,hSides⟩ :=
      d.exists_refinedPanel_triangles ⟨f,(i.1,i.2.1)⟩ i.2.2
    let P := track.P i.1
    let chart : Fin 2 → Plane → ℂ := ![P ∘ C,(P ∘ C) ∘ radialWedgeFlip]
    refine ⟨chart,L,?_,hEmbed,hProj,hCover,?_⟩
    · intro j
      obtain ⟨V,hV,hTri,hC,_,hD⟩ := hSmooth j
      exact ⟨V,hV,hTri,hC,hD⟩
    · intro t
      exact ⟨(hSides t).2.1,(hSides t).2.2.2.2⟩
  choose chart lift hSmooth hEmb hProj hStrips hSides using hLocal
  refine ⟨chart,lift,hSmooth,hEmb,hProj,hStrips,fun t i ↦ hSides i t,?_⟩
  simp_rw [hStrips]
  exact d.iUnion_panelStrip f

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData
