module

public import LeanGeometry.Ilmanen1995.CenteredChartEstimates
public import LeanGeometry.Ilmanen1995.WeakShrinkerChart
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
import all LeanGeometry.Ilmanen1995.MaterialNormalField
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Eliminating tangential variations using the differential of the graph projection -/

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

private noncomputable def positionNormal (L : Plane →L[ℝ] E) (y : E) :=
  y - ∑ i, ⟪y,L (frame i)⟫_ℝ • dualTangent (fun j ↦ L (frame j)) i

private noncomputable def sourceAt (π₀ : E →L[ℝ] Plane) (v : E)
    (G : Plane → E) (x y : Plane) : ℝ :=
  let N := positionNormal (fderiv ℝ G y) (G y)
  areaFactor (fderiv ℝ G y) * ⟪v,N - fderiv ℝ G x (π₀ N)⟫_ℝ / 2

private noncomputable def coordFunction (v : E) (G : Plane → E) (x : Plane) : ℝ :=
  ⟪v,G x⟫_ℝ

private noncomputable def fluxCoeffs (G : Plane → E) (x : Plane) : Coeffs :=
  coefficients (areaFactor (fderiv ℝ G x)) (fderiv ℝ G x)

private theorem normal_eq (h : IsProjectedSurfaceChart S U π₀ V G) (hx : x ∈ V) :
    chartNormalPosition G frame 0 x = positionNormal (fderiv ℝ G x) (G x) := by
  rw [chartNormalPosition,sub_zero,normalProjection_eq_sub_sum
    (h.regular.2.2 x hx).2.2.2]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem coord_derivative (h : DifferentiableAt ℝ G x) (v : E) (z : Plane) :
    fderiv ℝ (coordFunction v G) x z = ⟪v,fderiv ℝ G x z⟫_ℝ := by
  change fderiv ℝ ((innerSL ℝ v) ∘ G) x z = _
  rw [fderiv_comp x (innerSL ℝ v).differentiableAt h,(innerSL ℝ v).fderiv]
  rfl

private noncomputable def adjusted (π₀ : E →L[ℝ] Plane) (L : Plane →L[ℝ] E) (v : E) :=
  v - (L.comp π₀).adjoint v

private theorem adjusted_pair (π₀ : E →L[ℝ] Plane) (L : Plane →L[ℝ] E) (v w : E) :
    ⟪w,adjusted π₀ L v⟫_ℝ = ⟪v,w-L (π₀ w)⟫_ℝ := by
  rw [real_inner_comm,adjusted,inner_sub_left,ContinuousLinearMap.adjoint_inner_left,
    inner_sub_right,ContinuousLinearMap.comp_apply]

private theorem adjusted_derivative (h : IsProjectedSurfaceChart S U π₀ V G)
    (hx : x ∈ V) {y : Plane} (hy : y ∈ V) (v : E) (z : Plane) :
    ⟪fderiv ℝ G y z,adjusted π₀ (fderiv ℝ G x) v⟫_ℝ =
      (fderiv ℝ (coordFunction v G) y - fderiv ℝ (coordFunction v G) x) z := by
  have hp : π₀ (fderiv ℝ G y z) = z :=
    DFunLike.congr_fun (h.regular.2.2 y hy).2.1 z
  have hd (w : Plane) (hw : w ∈ V) :=
    (h.2.2.2.2.contDiffAt (h.2.1.mem_nhds hw)).differentiableAt_one
  rw [adjusted_pair,hp,inner_sub_right,sub_apply,
    coord_derivative (hd _ hy),coord_derivative (hd _ hx)]

private theorem scalar_divergence (h : IsProjectedSurfaceChart S U π₀ V G)
    (hx : x ∈ V) {y : Plane} (hy : y ∈ V) (v : E) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    areaFactor (fderiv ℝ G y) * chartTangentDivergence G frame
        (fun z ↦ φ z • adjusted π₀ (fderiv ℝ G x) v) y =
      pair φ (fun i z ↦ contract (fluxCoeffs G z)
        (fderiv ℝ (coordFunction v G) z - fderiv ℝ (coordFunction v G) x) i) y := by
  rw [chartTangentDivergence,pair,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_smul_const (hφ.differentiable (by simp) y),
    ContinuousLinearMap.smulRight_apply,real_inner_smul_right,fluxCoeffs,
    contract_coefficients,dualTangent,sum_inner,raised]
  simp_rw [real_inner_smul_left,adjusted_derivative h hx hy,inverseMetric]
  ring

omit [FiniteDimensional ℝ E] in
private theorem chart_integral (h : IsProjectedSurfaceChart S U π₀ V G)
    {f g : Plane → ℝ} (he : ∀ y ∈ V, areaFactor (fderiv ℝ G y) * f y = g y)
    (hz : ∀ y ∉ V, g y = 0) :
    (∫ y, f y ∂(volume.withDensity (coareaAreaDensity G V))) = ∫ y, g y := by
  have hm := measurable_coareaAreaDensity h.2.1 h.2.2.2.2
  have hf : ∀ᵐ z ∂volume, coareaAreaDensity G V z < ⊤ := by
    filter_upwards with z
    by_cases hv : z ∈ V
    · rw [coareaAreaDensity,indicator_of_mem hv]
      exact ENNReal.ofReal_lt_top
    · simp [coareaAreaDensity,hv]
  rw [integral_withDensity_eq_integral_toReal_smul hm hf]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hv : z ∈ V
  · rw [coareaAreaDensity,indicator_of_mem hv,ENNReal.toReal_ofReal
      (show 0 ≤ surfaceDensity G frame z from Real.sqrt_nonneg _)]
    exact he z hv
  · simp [coareaAreaDensity,hv,hz z hv]

private theorem centered_graph_equation (h : IsProjectedSurfaceChart S U π₀ V G)
    (hw : IsWeakShrinkerChartOn V G) (v : E) :
    CenteredEquation V (coordFunction v G) (areaFactor ∘ fderiv ℝ G)
      (fderiv ℝ G) (sourceAt π₀ v G) := by
  intro x hx φ hφ hc hs
  let w := adjusted π₀ (fderiv ℝ G x) v
  have hW : ContDiff ℝ 1 (fun z ↦ φ z • w) :=
    (hφ.of_le (by simp)).smul contDiff_const
  have hs' : tsupport (fun z ↦ φ z • w) ⊆ tsupport φ :=
    tsupport_smul_subset_left φ (fun _ ↦ w)
  have he := (hw _ hW (hc.of_isClosed_subset (isClosed_tsupport _) hs') (hs'.trans hs)).2.2
  have hz (z : Plane) (h : z ∉ V) : z ∉ tsupport φ := fun hn ↦ h (hs hn)
  have hi := chart_integral h (fun y hy ↦ scalar_divergence h hx hy v hφ) (by
    intro y hy
    have hh (i : Fin 2) : fderiv ℝ φ y (frame i) = 0 := notMem_support.mp fun hm ↦
      hz y hy (tsupport_fderiv_apply_subset ℝ (frame i) (subset_tsupport _ hm))
    simp [pair,hh])
  refine hi.symm.trans (he.trans ?_)
  rw [← integral_const_mul]
  apply chart_integral h
  · intro y hy
    rw [normal_eq h hy,inner_smul_right,show w = adjusted π₀ (fderiv ℝ G x) v from rfl,adjusted_pair,sourceAt]
    ring
  · intro y hy
    rw [notMem_support.mp (fun h' ↦ hz y hy (subset_tsupport _ h')),zero_mul]

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
