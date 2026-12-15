module

public import LeanGeometry.Ilmanen1995.LimitComponentBalls
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Hausdorff area of the actual embedded components -/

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

omit [FiniteDimensional ℝ E] in
private theorem measurable_image (he : IsClosedEmbedding (D.domRestrict S.position))
    {B : Set M} (hB : MeasurableSet B) (hb : B ⊆ D) : MeasurableSet (S.position '' B) := by
  have hh : S.position '' B =
      (D.domRestrict S.position) '' ((Subtype.val : D → M) ⁻¹' B) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hb hx⟩,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,rfl⟩
  rw [hh]
  exact he.measurableEmbedding.measurableSet_image.mpr (measurable_subtype_coe hB)

variable [SecondCountableTopology M]

private theorem piece_area (he : IsClosedEmbedding (D.domRestrict S.position))
    {B : Set M} (hB : MeasurableSet B) (hb : B ⊆ D) :
    S.area B = μHE[2] (S.position '' B) := by
  classical
  rcases B.eq_empty_or_nonempty with rfl|hn
  · simp
  choose i L e hx hsub _ hEmb using S.exists_local_projection_sheet
  let U (x : M) := (e x).source
  obtain ⟨T,hT,hU⟩ := TopologicalSpace.isOpen_iUnion_countable U (fun x ↦ (e x).open_source)
  have hcov : (⋃ z ∈ T, U z) = univ := hU.trans (eq_univ_of_forall
    fun x ↦ mem_iUnion.mpr ⟨x,hx x⟩)
  have hne : T.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    have hv : x ∈ ⋃ z ∈ T, U z := hcov.symm ▸ mem_univ x
    obtain ⟨z,hz⟩ := mem_iUnion.mp hv
    exact ⟨z,(mem_iUnion.mp hz).1⟩
  obtain ⟨b,heq⟩ := hT.exists_eq_range hne
  rw [heq,biUnion_range] at hcov
  let P (n : ℕ) := B ∩ disjointed (U ∘ b) n
  have hm (n) : MeasurableSet (P n) :=
    hB.inter (MeasurableSet.disjointed (fun j ↦ (e (b j)).open_source.measurableSet) n)
  have hp (n) : P n ⊆ D := inter_subset_left.trans hb
  have hall : (⋃ n, P n) = B := by
    dsimp only [P]
    rw [← inter_iUnion,iUnion_disjointed,show (⋃ n, (U ∘ b) n) = univ from hcov,inter_univ]
  have hd : Pairwise (Disjoint on P) := fun _ _ h ↦
    (disjoint_disjointed (U ∘ b) h).mono inter_subset_right inter_subset_right
  have hi : Pairwise (Disjoint on (fun n ↦ S.position '' P n)) := by
    intro n m hnm
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    have hyx' := he.injective (a₁ := ⟨y,hp _ hy⟩) (a₂ := ⟨x,hp _ hx⟩) hyx
    exact disjoint_left.mp (hd hnm) hx ((show y = x from congrArg Subtype.val hyx') ▸ hy)
  conv_lhs => rw [← hall,measure_iUnion hd hm]
  conv_rhs => rw [← hall,image_iUnion,measure_iUnion hi (fun n ↦ measurable_image he (hm n) (hp n))]
  refine tsum_congr fun n ↦ S.area_eq_euclideanHausdorffMeasure_image_of_chart
    (i (b n)) (e (b n)).open_source (hsub _) ?_ (hm n)
    (inter_subset_right.trans (disjointed_subset (U ∘ b) _))
  intro x hx y hy hxy
  exact congrArg Subtype.val ((hEmb (b n)).injective
    (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)

/-- The spatial marginal of an embedded closed material piece is the
unweighted Euclidean Hausdorff area of its image, including the boundary. -/
public theorem mass_partVarifold_of_embedding (hD : IsClosed D)
    (he : IsClosedEmbedding (D.domRestrict S.position)) :
    surfaceVarifoldMass (S.partVarifold D) =
      (μHE[2] : Measure E).restrict (S.position '' D) := by
  ext B hB
  rw [mass_part _ _ hB,Measure.restrict_apply hB,
    piece_area he (hD.measurableSet.inter (S.proper.continuous.measurable hB)) inter_subset_left,
    inter_comm D,image_preimage_inter]

variable {A : Fin m → Set M}

/-- For labels given by the covering-cut theorem the closedness needed
by the area identity follows from the material cut itself. -/
public theorem IsComponentLabeling.image_area (hl : S.IsComponentLabeling p a r m A)
    (j : Fin m) (he : IsClosedEmbedding ((A j).domRestrict S.position)) :
    surfaceVarifoldMass (S.partVarifold (A j)) =
      (μHE[2] : Measure E).restrict (S.position '' A j) :=
  mass_partVarifold_of_embedding (hl.closed_part j) he

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
