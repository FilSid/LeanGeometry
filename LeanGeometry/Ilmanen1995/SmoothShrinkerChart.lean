module

public import LeanGeometry.Ilmanen1995.HigherChartRegularity
import all LeanGeometry.Ilmanen1995.ChartHolderAlgebra
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.FrozenChartMetric
import all LeanGeometry.Ilmanen1995.DifferentiatedChartHolder
import all LeanGeometry.Ilmanen1995.VectorChartRegularity
import all LeanGeometry.Ilmanen1995.InteriorChartRegularity
import all LeanGeometry.Ilmanen1995.InteriorChartDifferences
import all LeanGeometry.Ilmanen1995.FrozenChartEquation
import all LeanGeometry.Ilmanen1995.FrozenChartVariation
import all LeanGeometry.Ilmanen1995.CenteredChartEquation
import all LeanGeometry.Ilmanen1995.CenteredChartEstimates
import all LeanGeometry.Ilmanen1995.CenteredShrinkerVariation
import all LeanGeometry.Ilmanen1995.ShrinkerGraphSecondDerivatives
import all LeanGeometry.Ilmanen1995.StrongChartEquation
import all LeanGeometry.Ilmanen1995.PointwiseShrinkerEquation
import all LeanGeometry.Ilmanen1995.MixedSurfaceVariation
import all LeanGeometry.Geometry.Submanifold.Variation.Chart
import all LeanGeometry.Ilmanen1995.TranslatedSurfaceTest
import all LeanGeometry.Ilmanen1995.WeakChartDerivative
import all LeanGeometry.Ilmanen1995.LinearChartThirdDerivatives
import all LeanGeometry.Ilmanen1995.HigherChartRegularity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Smoothness and the strong shrinker equation on the original weak chart -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

open MeasureTheory
open scoped InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {V : Set Plane} {a : ℝ} {u : Plane → ℝ} {G : Plane → E} {n : ℕ}
local notation "Coeffs" => Fin 2 → Fin 2 → ℝ
local notation "Dual" => Plane →L[ℝ] ℝ

variable {F : Plane → Plane →L[ℝ] E} {q : Plane → ℝ} {b : Plane → Plane → ℝ}
    {x p : Plane} {L : Plane →L[ℝ] E}
variable {S U : Set E} {π₀ : E →L[ℝ] Plane}
open Huisken1990
variable {A : Plane → Coeffs} {f g φ : Plane → ℝ} {v w y : Plane}

omit [FiniteDimensional ℝ E] in
private theorem metric_smooth (hl : Injective L) :
    ContDiffAt ℝ ∞ (fun (M : Plane →L[ℝ] E) (i j : Fin 2) ↦ inverseMetric M i j) L := by
  apply contDiffAt_pi.mpr
  intro i
  exact contDiffAt_pi.mpr ((smooth_metric hl).2 i)

omit [FiniteDimensional ℝ E] in
private theorem holder_graph_force (ho : IsOpen V) (ha : 0 < a) (ha' : a ≤ 1)
    (hg : HolderOrder V a G (n+1)) (v : E) :
    HolderOrder V a (graphForce G v) n := by
  have hd := (hg.fderiv_order ho ha ha').pair
    (HolderOrder.smooth ho ha ha' (contDiff_id (E := Plane)) n) ho ha
  have hz := (hg.lower ho ha ha').pair hd ho ha
  exact hz.comp (Φ := fun z : E × (Plane →L[ℝ] E) × Plane ↦
    -⟪v,z.1 - z.2.1 z.2.2⟫_ℝ / 2) ho ha ha' (fun _ _ ↦ by
      apply ContDiffAt.div_const
      apply ContDiffAt.neg
      exact contDiffAt_const.inner ℝ (contDiffAt_fst.sub
        ((contDiffAt_fst.comp _ contDiffAt_snd).clm_apply (contDiffAt_snd.comp _ contDiffAt_snd))))

private theorem graph_all_orders (h : IsProjectedSurfaceChart S U π₀ V G)
    (hw : IsWeakShrinkerChartOn V G) (hg : HolderOrder V (1/2) G 2) (n : ℕ) :
    HolderOrder V (1/2) G (n+2) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    have ha : 0 < (1:ℝ)/2 := by norm_num
    have ha' : (1:ℝ)/2 < 1 := by norm_num
    have hd := ih.fderiv_order h.2.1 ha ha'.le
    have hA : HolderOrder V (1/2) (metricField (fderiv ℝ G)) (n+1) :=
      hd.comp h.2.1 ha ha'.le (fun _ hx ↦ metric_smooth (projection_bound h hx).1)
    refine projected_coordinates h.2.1 ha ha'.le ?_
    intro v
    have hu : HolderOrder V (1/2) (coordFunction v G) (n+2) :=
      ih.comp (Φ := innerSL ℝ v) h.2.1 ha ha'.le (fun _ _ ↦ (innerSL ℝ v).contDiff.contDiffAt)
    exact linear_gain h.2.1 ha ha' hd.c1.continuousOn (show 0 < ‖π₀‖+1 by positivity)
      (fun _ hx ↦ projection_bound h hx) hA hu (holder_graph_force h.2.1 ha ha'.le ih v)
      (fun _ hx ↦ graph_equation h hw hg v hx)

end SurfaceSchauder

open SurfaceSchauder

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set Plane} {G : Plane → E} {S U : Set E} {π₀ : E →L[ℝ] Plane}

/-- Interior regularity for a projected chart satisfying the weak
shrinker identity. The same chart is smooth and satisfies (5) at every
parameter, with the full trace convention for mean curvature. -/
public theorem IsWeakShrinkerChartOn.smooth_of_projected
    (hw : IsWeakShrinkerChartOn V G) (h : IsProjectedSurfaceChart S U π₀ V G)
    {K : ℝ} (hK : 0 ≤ K)
    (hh : ∀ x ∈ V, ∀ y ∈ V, ‖fderiv ℝ G y - fderiv ℝ G x‖ ≤ K * Real.sqrt ‖y-x‖) :
    ContDiffOn ℝ ∞ G V ∧ ∀ x ∈ V, chartShrinkerResidual 1 G frame 0 x = 0 := by
  have hg := quadratic_gain h hw (holder_of_half h hK hh)
  refine ⟨contDiffOn_infty.mpr fun n ↦ ?_,fun _ hx ↦ graph_residual h hw hg hx⟩
  exact ((graph_all_orders h hw hg n).classical h.2.1 (by norm_num) (by norm_num)).of_le
    (by exact_mod_cast Nat.le_add_right n 2)

end LeanGeometry.Ilmanen1995
