module

public import LeanGeometry.Ilmanen1995.RegularBallMaterialTriangleCover
import LeanGeometry.Ilmanen1995.RegularBallCutOpenFace

/-! # Material triangles in the native atlas of the regular closed cut -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology
open scoped unitInterval

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

namespace ProperImmersedSurfaceSlice

variable {M E A : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}

local notation "section[" s ", " a ", " b ", " d "]" =>
  ProperImmersedSurfaceSlice.position s ⁻¹' Metric.ball a b \ RegularBallCoordinateArrangement.graph d

variable {F : MaterialFaceSlitFamily (section[S, y, r, D])} {k : ℕ} {path : A → I → M}

/-- The actual triangles of all cut-open faces, put back into the native
material atlas of the same regular cut. -/
public structure IndexedRegularBallCut (d : RegularBallSharedChordData F k path) where
  finiteFaces : Finite (ConnectedComponents ↥(section[S, y, r, D]))
  idx : (ConnectedComponents ↥(section[S, y, r, D])) → ℕ
  pieces : ∀ f : ConnectedComponents ↥(section[S, y, r, D]), d.IndexedMaterialTriangles f
  in_target : ∀ (f : ConnectedComponents ↥(section[S, y, r, D])) (i : (pieces f).Core ⊕ d.Panel f × Fin 2), MapsTo ((pieces f).chart i) Δ (S.charts (idx f)).target
  material : ∀ (f : ConnectedComponents ↥(section[S, y, r, D]))
    (i : (pieces f).Core ⊕ d.Panel f × Fin 2) (z : Δ), S.inverse (idx f) ((pieces f).chart i z.val) =
    ((pieces f).lift i z).project.val
  closed_cover : (⋃ f, ⋃ i, (S.inverse (idx f) ∘ (pieces f).chart i) '' Δ) =
    S.position ⁻¹' Metric.closedBall y r

variable {d : RegularBallSharedChordData F k path} (C : IndexedRegularBallCut d)

/-- The common index of all actual triangles on the material cut. -/
@[expose] public def IndexedRegularBallCut.Triangle :=
  Σ f : (ConnectedComponents ↥(section[S, y, r, D])), (C.pieces f).Core ⊕ (d.Panel f × Fin 2)

public instance IndexedRegularBallCut.finiteTriangle : Finite C.Triangle := by
  let : Finite (ConnectedComponents ↥(section[S, y, r, D])) := C.finiteFaces
  let (f : ConnectedComponents ↥(section[S, y, r, D])) :
      Finite ((C.pieces f).Core ⊕ (d.Panel f × Fin 2)) := by
    let := (C.pieces f).finiteCore
    unfold RegularBallSharedChordData.Panel
    infer_instance
  unfold IndexedRegularBallCut.Triangle
  infer_instance

/-- The native coordinate chart of each triangle from the common index. -/
@[expose] public def IndexedRegularBallCut.coordinates (i : C.Triangle) : Plane → Plane :=
  (C.pieces i.1).chart i.2

/-- Material parametrization of each actual triangle through its atlas chart. -/
@[expose] public def IndexedRegularBallCut.materialFace (i : C.Triangle) : Plane → M :=
  S.inverse (C.idx i.1) ∘ C.coordinates i

omit [T2Space M] in
public theorem IndexedRegularBallCut.iUnion_materialFace :
    (⋃ i : C.Triangle, C.materialFace i '' Δ) = S.position ⁻¹' Metric.closedBall y r := by
  change (⋃ i : Σ f : (ConnectedComponents ↥(section[S, y, r, D])), (C.pieces f).Core ⊕ d.Panel f × Fin 2,
    (S.inverse (C.idx i.1) ∘ (C.pieces i.1).chart i.2) '' Δ) = _
  rw [Set.iUnion_sigma]
  exact C.closed_cover

set_option maxHeartbeats 1150000 in
/-- The finite actual projected triangle cover consumes the common
chord subdivision on this very cut, together with the charts and cuts
that produced it. The physical support is the closed regular section. -/
public theorem exists_indexedRegularBallCut [FiniteDimensional ℝ E]
    (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (idx : (ConnectedComponents ↥(section[S, y, r, D])) → ℕ)
    (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (idx f)))
    (hMin : ∀ f, PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn (section[S, y, r, D]) (F.representative f).val) (F.cuts f)) :
    Nonempty (IndexedRegularBallCut d) := by
  classical
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  have hU : IsOpen (section[S, y, r, D]) := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hOpen (f : (ConnectedComponents ↥(section[S, y, r, D]))) : IsOpen (F.finalFace f) := by
    rw [← F.prefixFace_length f]
    exact F.isOpen_prefixFace f hU _
  let P (f : (ConnectedComponents ↥(section[S, y, r, D]))) := Classical.choice (d.exists_indexedMaterialTriangles f (hOpen f))
  have hSource (f : (ConnectedComponents ↥(section[S, y, r, D]))) (i) (z : Δ) :
      ((P f).lift i z).project.val ∈ (S.charts (idx f)).source := by
    rw [← materialComplexChart_source, ← hCharts]
    apply F.closure_source f
    exact closure_mono (show F.finalFace f ⊆ _ from sdiff_subset)
      ((P f).lift i z).project.property
  have hRead (f : (ConnectedComponents ↥(section[S, y, r, D]))) (i) (z : Δ) :
      (P f).chart i z.val = S.charts (idx f) ((P f).lift i z).project.val := by
    rw [(P f).readout,hCharts]
    change Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm
      (S.charts (idx f) ((P f).lift i z).project.val)) = _
    exact Complex.equivRealProdCLM.apply_symm_apply _
  have hMap (f : (ConnectedComponents ↥(section[S, y, r, D]))) (i) : MapsTo ((P f).chart i) Δ (S.charts (idx f)).target := by
    intro z hz
    rw [hRead f i ⟨z,hz⟩]
    exact (S.charts (idx f)).map_source (hSource f i ⟨z,hz⟩)
  have hM (f : (ConnectedComponents ↥(section[S, y, r, D]))) (i) (z : Δ) :
      S.inverse (idx f) ((P f).chart i z.val) = ((P f).lift i z).project.val := by
    rw [S.inverse_eq _ (hMap f i z.property),hRead,
      (S.charts (idx f)).left_inv (hSource f i z)]
  have hPerFace (f : (ConnectedComponents ↥(section[S, y, r, D]))) : (⋃ i, (S.inverse (idx f) ∘ (P f).chart i) '' Δ) =
      closure (F.finalFace f) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hx
      rw [Function.comp_apply,hM f i ⟨z,hz⟩]
      exact ((P f).lift i ⟨z,hz⟩).project.property
    · intro hx
      have hB (q : ↥(closure (F.finalFace f))) :
          ∃ ι : Type, Nonempty (MaterialCenteredBankFamily (F.finalFace f) q.val ι) := by
        obtain ⟨ι,_,hBank⟩ :=
          D.exists_centered_finalFace_banks hr hC2 F idx hCharts hMin f q.property
        exact ⟨ι,hBank⟩
      obtain ⟨l,hl⟩ := MaterialCutOpen.surjective_project hB ⟨x,hx⟩
      have hL := (P f).cover.symm ▸ (mem_univ l)
      obtain ⟨i,z,hz⟩ := mem_iUnion.mp hL
      exact mem_iUnion.mpr ⟨i,z.val,z.property,
        (hM f i z).trans (congrArg (fun q : MaterialCutOpen (F.finalFace f) ↦ q.project.val)
          hz |>.trans (congrArg Subtype.val hl))⟩
  refine ⟨⟨D.finite_material_faces hr,idx,P,hMap,hM,?_⟩⟩
  simp_rw [hPerFace]
  exact D.iUnion_closure_finalFace_eq_materialClosedBall hr F

end ProperImmersedSurfaceSlice
end LeanGeometry.Ilmanen1995
