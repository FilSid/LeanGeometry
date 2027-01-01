module

public import LeanGeometry.Ilmanen1995.AnnularDensitySum

/-! # Matching the material region with a filled annulus

On the punctured target the material inclusion transports whole
connected components. It also transports their counted measures,
regardless of the overlap between the images of different ends.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

/-- The preimage of a punctured neighbourhood lies in the range of
the inclusion. Thus the image of a component is a full annulus. -/
public theorem image_component_eq_annulus {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {i : Y → X} (hi : IsOpenEmbedding i)
    {S : Set X} (hsub : S ⊆ range i) {n : ℕ} {ψ : Fin n → 𝔻* → X}
    (he : ∀ j, IsOpenEmbedding (ψ j))
    (hp : Pairwise fun j k ↦ Disjoint (range (ψ j)) (range (ψ k)))
    (hc : S = ⋃ j, range (ψ j)) {y : Y} (hy : i y ∈ S) :
    ∃ j, i '' connectedComponentIn (i ⁻¹' S) y = range (ψ j) := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hc ▸ hy : i y ∈ ⋃ j, range (ψ j))
  obtain ⟨x,_,hx⟩ := radial_annulus_component he hp hc j
  have hj' : range (ψ j) = connectedComponentIn S (i y) :=
    hx.trans (connectedComponentIn_eq (hx.le hj))
  have hjs : range (ψ j) ⊆ S := hj'.le.trans (connectedComponentIn_subset _ _)
  refine ⟨j,Subset.antisymm ?_ ?_⟩
  · rw [hj']
    refine (isPreconnected_connectedComponentIn.image i hi.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hy)) ?_
    exact (image_mono (connectedComponentIn_subset _ _)).trans (image_preimage_subset _ _)
  · have ht : IsPreconnected (range (ψ j)) := hj'.symm ▸ isPreconnected_connectedComponentIn
    have hpre := ht.preimage_of_isOpenMap hi.injective hi.isOpenMap (hjs.trans hsub)
    have hh : i ⁻¹' range (ψ j) ⊆ connectedComponentIn (i ⁻¹' S) y :=
      hpre.subset_connectedComponentIn hj (preimage_mono hjs)
    exact (image_preimage_eq_of_subset (hjs.trans hsub)).ge.trans (image_mono hh)

/-- Ambient fibres on the material region correspond bijectively to
the parametrized fibres on the filled surface. -/
public theorem EmbeddedShrinkerChartAtlas.regionMeasure_eq_of_image
    {X E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (A : EmbeddedShrinkerChartAtlas E) {i : A.manifold → X} {f : X → E}
    {V : Set A.manifold} {ψ : Z → X} (hi : Injective i) (hψ : Injective ψ)
    (hf : ∀ z, f (i z) = A.immersion z) (he : i '' V = range ψ) :
    A.regionMeasure V = (μHE[2] : Measure E).withDensity
      (fun z ↦ (Nat.card ↥((f ∘ ψ) ⁻¹' {z}) : ℝ≥0∞)) := by
  unfold regionMeasure
  congr 1
  funext z
  have h₁ : BijOn i (V ∩ A.immersion ⁻¹' {z}) (range ψ ∩ f ⁻¹' {z}) := by
    rw [← he]
    refine ⟨fun a ha ↦ ⟨mem_image_of_mem _ ha.1,(hf a).trans ha.2⟩,hi.injOn,?_⟩
    rintro _ ⟨⟨a,ha,rfl⟩,hz⟩
    exact ⟨a,⟨ha,(hf a).symm.trans hz⟩,rfl⟩
  have h₂ : BijOn ψ ((f ∘ ψ) ⁻¹' {z}) (range ψ ∩ f ⁻¹' {z}) := by
    refine ⟨fun a ha ↦ ⟨mem_range_self _,ha⟩,hψ.injOn,?_⟩
    rintro _ ⟨⟨a,rfl⟩,ha⟩
    exact ⟨a,ha,rfl⟩
  rw [Nat.card_congr (h₁.equiv i),Nat.card_congr (h₂.equiv ψ)]

end LeanGeometry.Ilmanen1995
