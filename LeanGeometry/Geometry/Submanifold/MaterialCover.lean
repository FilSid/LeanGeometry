module

public import LeanGeometry.Huisken1990.ManifoldCoordinates

/-! # Smooth material covers

Use the same finite cover for all immersions of a compact manifold.
The historical declaration names remain available to existing clients.
-/

namespace LeanGeometry.Huisken1990
open Set Filter Function Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

noncomputable section
local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "I(" n ")" => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
local notation "X(" n ")" => (Fin n → ℝ)
local notation "D(" n ")" => 𝓘(ℝ, Fin n → ℝ)

/-- A finite smooth coordinate cover of the material manifold. Its construction
is independent of the immersion, time, and choice of reference measure. -/
public structure SmoothMaterialCover (n : ℕ) (P : Type*) [TopologicalSpace P]
    [ChartedSpace V(n) P] [MeasurableSpace P] where
  count : ℕ
  coords : MaterialCoordinates count n P
  open_chart : ∀ i, IsOpenEmbedding (coords.chart i)
  smooth_chart : ∀ i, ContMDiff D(n) I(n) ∞ (coords.chart i)
  smooth_inverse : ∀ i, ∃ z : P → X(n), LeftInverse z (coords.chart i) ∧
    ContMDiffOn I(n) D(n) ∞ z (range (coords.chart i))

/-- Choose one material cover, once for every slice of every flow on P. -/
public def classicalMaterialCover (n : ℕ) (P : Type*) [TopologicalSpace P]
    [ChartedSpace V(n) P] [IsManifold I(n) ∞ P] [CompactSpace P]
    [MeasurableSpace P] [BorelSpace P] : SmoothMaterialCover n P := by
  let h := exists_materialCoordinates (n := n) (P := P)
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2⟩

end
end LeanGeometry.Huisken1990
