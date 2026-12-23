module
import Mathlib.Util.AssertNoSorry
import PaperLib.Geometry.Riemannian.SubmanifoldVariation.FirstVariation

open Filter Manifold MeasureTheory Module Set
open scoped ContDiff InnerProductSpace Manifold Topology
section FirstVariation

open PaperLib.Geometry.Riemannian.SubmanifoldVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

example {X : ℝ → M → F} (t : ℝ)
    (hX : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ (Function.uncurry X))
    (hinj : ∀ τ : ℝ, ∀ x : M, Function.Injective (mvfderiv I (X τ) x)) :
    let hslice : ∀ τ : ℝ, ContMDiff I 𝓘(ℝ, F) ∞ (X τ) := fun _ ↦
      hX.comp (contMDiff_const.prodMk contMDiff_id)
    HasDerivAt (fun τ ↦ inducedTotalVolume I M (X τ) (hslice τ) (hinj τ))
      (-∫ x, inner ℝ (inducedMeanCurvature I (X t) (hslice t) (hinj t) x)
          (variationVelocity X t x)
        ∂inducedVolume I M (X t) (hslice t) (hinj t)) t :=
  hasDerivAt_inducedTotalVolume_univ t hX hinj

end FirstVariation

assert_no_sorry PaperLib.Geometry.Riemannian.SubmanifoldVariation.hasDerivAt_inducedTotalVolume_univ
#print axioms PaperLib.Geometry.Riemannian.SubmanifoldVariation.hasDerivAt_inducedTotalVolume_univ
