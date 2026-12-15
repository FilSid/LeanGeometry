module

public import LeanGeometry.Ilmanen1995.GaussianBlowupComponents
import all LeanGeometry.Ilmanen1995.MaterialComponents

/-! # Joint position–plane measures on labeled components -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace Manifold ENNReal NNReal

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

namespace ProperImmersedSurfaceSlice

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : ProperImmersedSurfaceSlice M E} {p : E}
    {a r b s : ℝ} {m : ℕ} {D : Set M}

/-- Restrict the area in the material surface before marking the image.
This distinguishes different sheets even on coincident open pieces. -/
@[expose] public noncomputable def partVarifold (X : ProperImmersedSurfaceSlice M E) (U : Set M) :
    Measure (SurfaceVarifoldPoint E) :=
  materialSurfaceVarifold (X.area.restrict U) X.position X.tangentPlane

public theorem mass_partVarifold (X : ProperImmersedSurfaceSlice M E) (U : Set M) :
    surfaceVarifoldMass (X.partVarifold U) = (X.area.restrict U).map X.position :=
  surfaceVarifoldMass_materialSurfaceVarifold _ X.proper.continuous.measurable
    X.continuous_tangentPlane.measurable

private theorem part_le : S.partVarifold D ≤ S.varifold := by
  exact Measure.map_mono Measure.restrict_le_self
    (S.proper.continuous.measurable.prodMk S.continuous_tangentPlane.measurable)

private theorem part_finite : IsFiniteMeasureOnCompacts (S.partVarifold D) := by
  let := S.area_compact_finite
  exact isFiniteMeasureOnCompacts_materialSurfaceVarifold _ S.proper
    S.proper.continuous.measurable S.continuous_tangentPlane.measurable

private theorem mass_part (X : ProperImmersedSurfaceSlice M E) (U : Set M) {B : Set E}
    (hB : MeasurableSet B) :
    (surfaceVarifoldMass (X.partVarifold U)) B = X.area (U ∩ X.position ⁻¹' B) := by
  rw [mass_partVarifold,Measure.map_apply X.proper.continuous.measurable hB,
    Measure.restrict_apply (X.proper.continuous.measurable hB),inter_comm]

/-- Label the entire connected components of a regular material cut by
a finite index set. The radius is shared by all components of that cut. -/
@[expose] public def IsComponentLabeling (X : ProperImmersedSurfaceSlice M E) (y : E)
    (u t : ℝ) (n : ℕ) (A : Fin n → Set M) : Prop :=
  X.IsCoveringMaterialCut y u t n ∧
    ∃ e : Fin n ≃ ConnectedComponents ↥(X.position ⁻¹' Metric.closedBall y t),
      ∀ j, A j = materialComponent (e j)

omit [BorelSpace M] [BorelSpace E] in
private theorem label_cut (h : S.IsCoveringMaterialCut p a r m) :
    ∃ A, S.IsComponentLabeling p a r m A := by
  obtain ⟨_,hf,_,he,_⟩ := h.2.2.1
  let e := (Finite.equivFinOfCardEq he).symm
  exact ⟨fun j ↦ materialComponent (e j),h,e,fun _ ↦ rfl⟩

variable {A : Fin m → Set M}

omit [BorelSpace M] [BorelSpace E] in
private theorem IsComponentLabeling.closed_part (h : S.IsComponentLabeling p a r m A)
    (j : Fin m) : IsClosed (A j) := by
  obtain ⟨_,e,he⟩ := h
  rw [he]
  exact component_closed (Metric.isClosed_closedBall.preimage S.proper.continuous) _

omit [BorelSpace M] [BorelSpace E] in
private theorem IsComponentLabeling.open_part (h : S.IsComponentLabeling p a r m A)
    (j : Fin m) : IsOpen (A j ∩ S.position ⁻¹' Metric.ball p r) := by
  obtain ⟨hr,e,he⟩ := h
  let := hr.2.2.1.2.1
  rw [he]
  exact open_component_part (Metric.isOpen_ball.preimage S.proper.continuous)
    (preimage_mono Metric.ball_subset_closedBall) _

/-- Exact position–plane decomposition on a closed cut, including its boundary. -/
public theorem IsComponentLabeling.sum_partVarifold (h : S.IsComponentLabeling p a r m A) :
    ∑ j, S.partVarifold (A j) =
      S.varifold.restrict (Prod.fst ⁻¹' Metric.closedBall p r) := by
  have hA := h.closed_part
  obtain ⟨_,e,he⟩ := h
  have hc : ⋃ j, A j = S.position ⁻¹' Metric.closedBall p r := by
    simp only [he,e.surjective.iUnion_comp materialComponent,component_cover]
  have hd : Pairwise (Disjoint on A) := by
    intro i j hij
    change Disjoint (A i) (A j)
    rw [he,he]
    exact component_disjoint _ (e.injective.ne hij)
  let f := fun x ↦ (S.position x,S.tangentPlane x)
  have hf : Measurable f :=
    S.proper.continuous.measurable.prodMk S.continuous_tangentPlane.measurable
  change (∑ j, (S.area.restrict (A j)).map f) =
    (S.area.map f).restrict (Prod.fst ⁻¹' Metric.closedBall p r)
  rw [Measure.restrict_map hf (measurable_fst Metric.isClosed_closedBall.measurableSet)]
  change _ = (S.area.restrict (S.position ⁻¹' Metric.closedBall p r)).map f
  rw [← hc,Measure.restrict_iUnion hd (fun j ↦ (hA j).measurableSet),
    Measure.map_sum hf.aemeasurable,Measure.sum_fintype]

end ProperImmersedSurfaceSlice

private theorem compact_in_limit_ball {E : Type*} [MetricSpace E] {p : E} {s : ℝ}
    {K : Set E} (hK : IsCompact K)
    (hs : K ⊆ Metric.ball p s) : ∃ u < s, K ⊆ Metric.ball p u := by
  rcases K.eq_empty_or_nonempty with rfl|h
  · exact ⟨s-1,sub_lt_self _ zero_lt_one,empty_subset _⟩
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn h (continuous_id.dist continuous_const :
    Continuous (fun x ↦ dist x p)).continuousOn
  obtain ⟨u,hu,hu'⟩ := exists_between (Metric.mem_ball.mp (hs hx))
  exact ⟨u,hu',fun z hz ↦ Metric.mem_ball.mpr ((hmax hz).trans_lt hu)⟩

end LeanGeometry.Ilmanen1995
