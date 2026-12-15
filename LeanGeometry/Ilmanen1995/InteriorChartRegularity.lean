module

public import LeanGeometry.Ilmanen1995.InteriorChartDifferences
public import LeanGeometry.Ilmanen1995.ThirdSurfaceDifferences
public import LeanGeometry.Ilmanen1995.SurfaceDifferenceDerivative
import all LeanGeometry.Ilmanen1995.SurfaceSmoothingProfiles
import all LeanGeometry.Ilmanen1995.FrozenChartMetric
import all LeanGeometry.Ilmanen1995.FrozenSurfaceKernel
import all LeanGeometry.Ilmanen1995.ScaledSurfaceKernels
import all LeanGeometry.Ilmanen1995.FrozenChartVariation
import all LeanGeometry.Ilmanen1995.SurfaceAverageLimit
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.SurfaceKernelBounds
import all LeanGeometry.Ilmanen1995.MixedChartAverages
import all LeanGeometry.Ilmanen1995.FrozenChartEquation
import all LeanGeometry.Ilmanen1995.ChartScaleEstimates
import all LeanGeometry.Ilmanen1995.SurfaceScaleSummation
import all LeanGeometry.Ilmanen1995.InteriorChartDifferences
import all LeanGeometry.Ilmanen1995.DyadicSurfaceQuotients
import all LeanGeometry.Ilmanen1995.SurfaceDifferenceDerivative
import all LeanGeometry.Ilmanen1995.ThirdSurfaceDifferences
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The two interior regularity gains for a frozen equation -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

open MeasureTheory
open scoped InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Plane → Plane →L[ℝ] E} {u : Plane → ℝ} {p : Plane} {a : ℝ}

private theorem FrozenNear.first (hf : FrozenNear u F p (1+a)) (ha : 0 < a) (ha' : a < 1) :
    LocalHolder (fderiv ℝ u) p a := by
  have h := hf.differences (k := 2) (by decide) (by linarith) (by norm_num; linarith)
  obtain ⟨U,hp,hU,hu,_⟩ := hf
  refine (h.first ha ?_).2
  filter_upwards [hp] with x hx
  exact hu.continuousOn.continuousAt (hU.mem_nhds hx)

private theorem FrozenNear.second (hf : FrozenNear u F p (2+a)) (ha : 0 < a) (ha' : a < 1) :
    (∀ᶠ x in 𝓝 p, DifferentiableAt ℝ (fderiv ℝ u) x) ∧
      LocalHolder (fderiv ℝ (fderiv ℝ u)) p a := by
  have h := hf.differences (k := 3) (by decide) (by linarith) (by norm_num; linarith)
  obtain ⟨U,hp,hU,hu,_⟩ := hf
  have hd : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ u x := by
    filter_upwards [hp] with x hx
    exact (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt_one
  refine (h.derivative ha hd).first ha ?_
  filter_upwards [hp] with x hx
  exact (hu.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hx)

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
