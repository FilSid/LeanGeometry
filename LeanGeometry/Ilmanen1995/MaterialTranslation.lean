module

public import LeanGeometry.Ilmanen1995.CoareaDensity
public import LeanGeometry.Ilmanen1995.MaterialSecondFundamental
public import LeanGeometry.Ilmanen1995.VectorFirstVariation
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Translation of an immersed material flow

Centering the flow at a fixed spatial pole preserves its induced measure,
immersion, and curvature. This uses equality of both spatial derivatives
before and after a constant translation.
-/

namespace LeanGeometry.Ilmanen1995

open Function Set
open scoped ContDiff

variable {X E ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [Fintype ι] [DecidableEq ι]

/-- The induced chart density is unchanged under translation. -/
public theorem surfaceDensity_sub_const (F : X → E) (e : ι → X) (x : X) (y : E) :
    Huisken1990.surfaceDensity (fun z ↦ F z - y) e x = Huisken1990.surfaceDensity F e x := by
  simp only [Huisken1990.surfaceDensity, fderiv_sub_const]

/-- The chart Gram density, including its target indicator, is invariant
under translation of the ambient position. -/
public theorem coareaAreaDensity_sub_const (F : ℝ × ℝ → E) (U : Set (ℝ × ℝ)) (y : E) :
    coareaAreaDensity (fun z ↦ F z - y) U = coareaAreaDensity F U := by
  simp only [coareaAreaDensity, surfaceDensity_sub_const]

variable [FiniteDimensional ℝ E]

/-- A constant spatial translation leaves the full mean curvature vector
unchanged in a fixed material chart. -/
public theorem chartMeanCurvatureVector_sub_const (F : X → E) (e : ι → X) (x : X) (y : E) :
    chartMeanCurvatureVector (fun z ↦ F z - y) e x = chartMeanCurvatureVector F e x := by
  have hD : fderiv ℝ (fun z ↦ F z - y) = fderiv ℝ F := funext fun _ ↦ fderiv_sub_const y
  simp only [chartMeanCurvatureVector, hD]

/-- The squared norm of the second fundamental form is invariant under
translation, with the same coordinate frame and inverse Gram matrix. -/
public theorem chartSecondFundamentalSq_sub_const (F : X → E) (e : Fin 2 → X) (x : X) (y : E) :
    chartSecondFundamentalSq (fun z ↦ F z - y) e x = chartSecondFundamentalSq F e x := by
  have hD : fderiv ℝ (fun z ↦ F z - y) = fderiv ℝ F := funext fun _ ↦ fderiv_sub_const y
  simp only [chartSecondFundamentalSq, chartNormalHessian, hD]

/-- Centering a regular material flow by a fixed ambient vector preserves
the joint regularity, independence of the spatial tangent frame, and
the vector mean curvature flow equation. -/
public theorem material_chart_mcf_sub_const {F : ℝ × X → E} {S : Set (ℝ × X)}
    (e : ι → X) (y : E) (hF : ContDiffOn ℝ 2 F S)
    (hImm : ∀ z ∈ S, LinearIndependent ℝ (fun i ↦ fderiv ℝ F z (0,e i)))
    (hFlow : ∀ z ∈ S, fderiv ℝ F z (1,0) =
      chartMeanCurvatureVector (fun w ↦ F (z.1,w)) e z.2) :
    let G (z : ℝ × X) := F z - y
    ContDiffOn ℝ 2 G S ∧
    (∀ z ∈ S, LinearIndependent ℝ (fun i ↦ fderiv ℝ G z (0,e i))) ∧
    (∀ z ∈ S, fderiv ℝ G z (1,0) = chartMeanCurvatureVector (fun w ↦ G (z.1,w)) e z.2) := by
  dsimp only
  exact ⟨hF.sub contDiffOn_const, fun z hz ↦ by simpa only [fderiv_sub_const] using hImm z hz,
    fun z hz ↦ by simpa only [fderiv_sub_const, chartMeanCurvatureVector_sub_const] using hFlow z hz⟩

end LeanGeometry.Ilmanen1995
