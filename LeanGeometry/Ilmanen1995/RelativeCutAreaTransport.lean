module

public import LeanGeometry.Ilmanen1995.GlobalMaterialCoarea
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Relative material area preserved by a local isometric extension -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E E' : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

private theorem surfaceDensity_eq_of_isometric_germ
    (L : E →ₗᵢ[ℝ] E') {F : Plane → E} {G : Plane → E'} {z : Plane}
    (hF : DifferentiableAt ℝ F z) (hEq : G =ᶠ[𝓝 z] L ∘ F) :
    Huisken1990.surfaceDensity G frame z = Huisken1990.surfaceDensity F frame z := by
  have hD : fderiv ℝ G z = L.toContinuousLinearMap.comp (fderiv ℝ F z) :=
    (hEq.fderiv_eq (𝕜 := ℝ)).trans
      ((L.toContinuousLinearMap.hasFDerivAt.comp z hF.hasFDerivAt).fderiv)
  unfold Huisken1990.surfaceDensity
  rw [hD]
  have hGram :
      Matrix.gram ℝ (fun i ↦ (L.toContinuousLinearMap.comp (fderiv ℝ F z)) (frame i)) =
      Matrix.gram ℝ (fun i ↦ fderiv ℝ F z (frame i)) := by
    ext i j
    exact L.inner_map_map _ _
  rw [hGram]

/-- Within an open region where two positions differ by a fixed linear
isometric inclusion, the induced Gram-area measures restrict to the same
material measure. Both measures use the same countable charts and their
actual inverse maps on chart targets, with arbitrary measurable extensions.
The equality is on material preimages and retains immersion multiplicity. -/
public theorem restrict_materialGramArea_eq_of_isometric_on
    (a : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M)
    (hp : ∀ i, Measurable (p i))
    (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (hCover : ∀ x, ∃ i, x ∈ (a i).source)
    (L : E →ₗᵢ[ℝ] E') {F : M → E} {G : M → E'} {U : Set M}
    (hU : IsOpen U) (hFG : EqOn G (L ∘ F) U)
    (hF : ∀ i, DifferentiableOn ℝ (F ∘ p i) (a i).target)
    {μ ν : Measure M}
    (hμ : ∀ i, μ.restrict (a i).source =
      (volume.withDensity (coareaAreaDensity (F ∘ p i) (a i).target)).map (p i))
    (hν : ∀ i, ν.restrict (a i).source =
      (volume.withDensity (coareaAreaDensity (G ∘ p i) (a i).target)).map (p i)) :
    μ.restrict U = ν.restrict U := by
  have hAll : (⋃ i, (a i).source) = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr (hCover x)
  refine measure_eq_of_restrict_countable_cover_eq (fun i ↦ (a i).source)
    (fun i ↦ (a i).open_source.measurableSet)
    (by rw [hAll,Measure.restrict_univ]) (by rw [hAll,Measure.restrict_univ]) ?_
  intro i
  have hAi : MeasurableSet (a i).source := (a i).open_source.measurableSet
  have hSwap (m : Measure M) :
      (m.restrict U).restrict (a i).source = (m.restrict (a i).source).restrict U := by
    rw [Measure.restrict_restrict hAi,Measure.restrict_restrict hU.measurableSet,inter_comm]
  rw [hSwap,hSwap,hμ,hν,Measure.restrict_map (hp i) hU.measurableSet,
    Measure.restrict_map (hp i) hU.measurableSet]
  congr 1
  have hPre : MeasurableSet (p i ⁻¹' U) := hp i hU.measurableSet
  rw [restrict_withDensity hPre,restrict_withDensity hPre]
  ext B hB
  rw [withDensity_apply _ hB,withDensity_apply _ hB,Measure.restrict_restrict hB]
  apply setLIntegral_congr_fun (hB.inter hPre)
  intro z hz
  by_cases hZ : z ∈ (a i).target
  · have hCont : ContinuousAt (p i) z := by
      have hOn : ContinuousOn (p i) (a i).target := (a i).continuousOn_symm.congr (hInv i)
      exact hOn.continuousAt ((a i).open_target.mem_nhds hZ)
    have hEq : G ∘ p i =ᶠ[𝓝 z] L ∘ F ∘ p i :=
      (hCont.eventually_mem (hU.mem_nhds hz.2)).mono fun z hz ↦ hFG hz
    have hDF := (hF i z hZ).differentiableAt ((a i).open_target.mem_nhds hZ)
    simp only [coareaAreaDensity,indicator_of_mem hZ,
      surfaceDensity_eq_of_isometric_germ L hDF hEq]
  · simp only [coareaAreaDensity,indicator_of_notMem hZ]

end LeanGeometry.Ilmanen1995
