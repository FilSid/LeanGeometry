module

public import LeanGeometry.Ilmanen1995.CoareaDensity
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases

/-! # Area under a planar change of chart

A fixed induced area measure in the original surface coordinates agrees on an
open chart with the pushforward of the Gram density of its parametrization.
The change of variables uses the absolute Jacobian, so no orientation choice
is needed.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The original planar Gram area and its reparametrization agree on the
source of an open chart. The total map `p` need only agree with the inverse
coordinates on the chart's target. -/
public theorem restrict_coareaAreaDensity_eq_chart (F : Plane → E) {U : Set Plane}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (e : OpenPartialHomeomorph Plane Plane)
    (hSource : e.source ⊆ U) (he : ContDiffOn ℝ 1 e.symm e.target)
    {p : Plane → Plane} (hp : Measurable p) (hInv : EqOn p e.symm e.target) :
    ((volume : Measure Plane).withDensity (coareaAreaDensity F U)).restrict e.source =
      (volume.withDensity (coareaAreaDensity (F ∘ p) e.target)).map p := by
  have : (volume : Measure Plane).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hFrame : frame = (⇑(Module.Basis.finTwoProd ℝ)) := by
    funext i
    fin_cases i <;> simp
  have hChartDensity : (volume.withDensity (coareaAreaDensity (F ∘ p) e.target)) =
      (volume.restrict e.target).withDensity (fun z ↦
        ENNReal.ofReal (Huisken1990.surfaceDensity (F ∘ p) frame z)) :=
    withDensity_indicator e.open_target.measurableSet _
  ext B hB
  rw [Measure.restrict_apply hB, Measure.map_apply hp hB, hChartDensity,
    withDensity_apply _ (hB.inter e.open_source.measurableSet), withDensity_apply _ (hp hB),
    Measure.restrict_restrict (hp hB)]
  let S := p ⁻¹' B ∩ e.target
  have hS : MeasurableSet S := (hp hB).inter e.open_target.measurableSet
  have hImage : e.symm '' S = B ∩ e.source := by
    ext z
    constructor
    · rintro ⟨y, ⟨hyB, hy⟩, rfl⟩
      refine ⟨?_, e.map_target hy⟩
      rw [← hInv hy]
      exact hyB
    · rintro ⟨hzB, hz⟩
      have hzT := e.map_source hz
      refine ⟨e z, ⟨?_, hzT⟩, e.left_inv hz⟩
      change p (e z) ∈ B
      rwa [hInv hzT, e.left_inv hz]
  have heD (z : Plane) (hz : z ∈ e.target) : DifferentiableAt ℝ e.symm z :=
    (he.differentiableOn one_ne_zero).differentiableAt (e.open_target.mem_nhds hz)
  calc
    _ = ∫⁻ x in B ∩ e.source, ENNReal.ofReal (Huisken1990.surfaceDensity F frame x) := by
      apply setLIntegral_congr_fun (hB.inter e.open_source.measurableSet)
      intro x hx
      exact indicator_of_mem (hSource hx.2) _
    _ = ∫⁻ z in S, ENNReal.ofReal |(fderiv ℝ e.symm z).toLinearMap.det| *
          ENNReal.ofReal (Huisken1990.surfaceDensity F frame (e.symm z)) := by
      rw [← hImage]
      exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
        (fun z hz ↦ (heD z hz.2).hasFDerivAt.hasFDerivWithinAt)
        (e.symm.injOn.mono inter_subset_right) _
    _ = _ := by
      apply setLIntegral_congr_fun hS
      intro z hz
      have hNear : ∀ᶠ y in 𝓝 z, y ∈ e.target := e.open_target.mem_nhds hz.2
      have hEq : F ∘ p =ᶠ[𝓝 z] F ∘ e.symm :=
        hNear.mono fun y hy ↦ congrArg F (hInv hy)
      have hFz : DifferentiableAt ℝ F (e.symm z) :=
        (hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hSource (e.map_target hz.2)))
      have hDensity :
          Huisken1990.surfaceDensity (F ∘ p) frame z =
            |(fderiv ℝ e.symm z).toLinearMap.det| * Huisken1990.surfaceDensity F frame (e.symm z) := by
        rw [hFrame]
        have hDeriv := hEq.fderiv_eq (𝕜 := ℝ)
        exact (congrArg (fun L : Plane →L[ℝ] E ↦ Real.sqrt
          (Matrix.gram ℝ (fun i ↦ L (Module.Basis.finTwoProd ℝ i))).det) hDeriv).trans
            (Huisken1990.surfaceDensity_comp_basis (Module.Basis.finTwoProd ℝ) (heD z hz.2) hFz)
      dsimp only
      rw [← ENNReal.ofReal_mul (abs_nonneg _), hDensity]

end LeanGeometry.Ilmanen1995
