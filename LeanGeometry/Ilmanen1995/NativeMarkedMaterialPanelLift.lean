module

public import LeanGeometry.Ilmanen1995.NativeMaterialAnnularPanel
public import LeanGeometry.Ilmanen1995.NativeChordPhaseNodes

/-! # The material lift at the same polygon and core nodes -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Function Set Topology Schoenflies
open scoped unitInterval

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Plane" => ℝ × ℝ
local notation "Q" => Schoenflies.Plane
local notation "Δ" => standardCoordinateTriangle
local notation "J" => Icc (0 : ℝ) 1

/-- The selected native annulus and its actual marked core chord give the
material panel identification over any closed subinterval of that chord.
The same marked longitude and depth determine its physical strip and its
material phase interval, including both endpoint visits. -/
public theorem NativeRefinedChordTrackData.exists_markedSubchord_materialPanel
    {M : Type*} [TopologicalSpace M] [T2Space M] {U : Set M}
    {F : MaterialFaceSlitFamily U} {f : ConnectedComponents ↥U}
    {phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))}
    {n k m : ℕ} {γ : Fin n → ℝ → ℂ}
    (data : NativeRefinedChordTrackData phase γ k m)
    (hk : 2 ≤ k)
    (hRead : ∀ (i : Fin n) (t : I), γ i t.val =
      F.chart f (phase (materialVisitPhase i t.val)).val.project.val)
    {K : Geometry.SimplicialComplex ℝ Q} (i : Fin n) (j : Fin k)
    (marks : @NativeChordMarkData n k m data.a data.η data.δ data.R data.h data.e
      data.mesh data.size data.P K i j)
    {u₀ u₁ : ℝ} (h₀ : u₀ ∈ J) (h₁ : u₁ ∈ J) (hOrder : u₀ ≤ u₁) :
    let Z : Set Plane := {z | ∃ t ∈ Icc u₀ u₁, z.1 = marks.q t ∧ z.2 ∈ Icc 0 (marks.depth t)}
    InjOn (data.P i) Z →
    ∃ H : ↥((data.P i) '' Z) ≃ₜ
        ↥(materialAnnulusOver data.annulus (materialVisitPhase i '' Icc (marks.q u₀) (marks.q u₁))),
      (∀ z, complexToSchoenfliesPlane (F.chart f (H z).val.project.val) =
        complexToSchoenfliesPlane z.val) ∧
      ∀ (z : ↥((data.P i) '' Z)) t, t ∈ Icc u₀ u₁ → ∀ u : I,
        z.val = data.P i (marks.q t,u.val*marks.depth t) ↔
          (H z).val = data.annulus (materialVisitPhase i (marks.q t),u) := by
  intro Z hI
  let : T2Space (MaterialCutOpen (F.finalFace f)) := MaterialCutOpen.t2Space
  refine data.mesh.exists_materialSubchord_panelHomeomorph data.step_pos data.width_pos hk
    data.target data.annulus data.embedded
    (fun x ↦ complexToSchoenfliesPlane (F.chart f x.project.val)) data.positive
    i j marks.regular ?_ (data.P i) (data.forward i).1.continuousOn ?_ (fun x hx s hTarget ↦ data.signed i x s hx hTarget)
    h₀ h₁ hOrder hI
  · intro t ht
    obtain ⟨hQ,hDepth,hSmall,_,hHeight⟩ := marks.chord_read t ht
    exact ⟨hQ,hDepth,hSmall,hHeight⟩
  · intro x hx
    rw [data.outer,(data.forward i).2.2 ⟨x,hx⟩,hRead i ⟨x,hx⟩]

/-- Physical triangular charts of a marked native subchord lift to its
original labelled material panel. Both kinds of panel edge are preserved
by the same normalized-depth readout at every point of the closed chord. -/
public theorem NativeRefinedChordTrackData.exists_markedSubchord_materialTriangles
    {M ι : Type*} [TopologicalSpace M] [T2Space M] {U : Set M}
    {F : MaterialFaceSlitFamily U} {f : ConnectedComponents ↥U}
    {phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))}
    {n k m : ℕ} {γ : Fin n → ℝ → ℂ}
    (data : NativeRefinedChordTrackData phase γ k m)
    (hk : 2 ≤ k)
    (hRead : ∀ (i : Fin n) (t : I), γ i t.val =
      F.chart f (phase (materialVisitPhase i t.val)).val.project.val)
    {K : Geometry.SimplicialComplex ℝ Q} (i : Fin n) (j : Fin k)
    (marks : @NativeChordMarkData n k m data.a data.η data.δ data.R data.h data.e
      data.mesh data.size data.P K i j)
    {u₀ u₁ : ℝ} (h₀ : u₀ ∈ J) (h₁ : u₁ ∈ J) (hOrder : u₀ ≤ u₁)
    (d : ι → Plane → ℂ) (hD : ∀ v, IsClosedEmbedding (fun z : Δ ↦ d v z.val)) :
    let Z : Set Plane := {z | ∃ t ∈ Icc u₀ u₁, z.1 = marks.q t ∧ z.2 ∈ Icc 0 (marks.depth t)}
    InjOn (data.P i) Z → (⋃ v, d v '' Δ) = (data.P i) '' Z →
    ∃ L : ι → Δ → MaterialCutOpen (F.finalFace f),
      (∀ v, IsClosedEmbedding (L v)) ∧
      (⋃ v, range (L v)) =
        materialAnnulusOver data.annulus (materialVisitPhase i '' Icc (marks.q u₀) (marks.q u₁)) ∧
      (∀ v z, F.chart f (L v z).project.val = d v z.val) ∧
      (∀ v w z y, L v z = L w y ↔ d v z.val = d w y.val) ∧
      ∀ v z t, t ∈ Icc u₀ u₁ → ∀ u : I,
        d v z.val = data.P i (marks.q t,u.val*marks.depth t) ↔
          L v z = data.annulus (materialVisitPhase i (marks.q t),u) := by
  intro Z hI hCover
  let : T2Space (MaterialCutOpen (F.finalFace f)) := MaterialCutOpen.t2Space
  obtain ⟨H,hP,hSection⟩ := data.exists_markedSubchord_materialPanel hk hRead i j marks h₀ h₁ hOrder hI
  obtain ⟨L,hEmb,hUnion,hProject,hEq,hHL⟩ := exists_materialPanel_triangleLifts data.annulus
    (fun x ↦ complexToSchoenfliesPlane (F.chart f x.project.val)) H hP d hD hCover
  refine ⟨L,hEmb,hUnion,fun v z ↦ complexToSchoenfliesPlane.injective (hProject v z),hEq,?_⟩
  intro v z t ht u
  have hSource : d v z.val ∈ (data.P i) '' Z :=
    hCover ▸ mem_iUnion.mpr ⟨v,mem_image_of_mem _ z.property⟩
  let y : ↥((data.P i) '' Z) := ⟨d v z.val,hSource⟩
  have hL : L v z = (H y).val := (hHL v z y).mpr rfl
  rw [hL]
  exact hSection y t ht u

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
