module

public import LeanGeometry.Ilmanen1995.ShrinkerGraphSecondDerivatives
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
import all LeanGeometry.Geometry.Submanifold.Variation.Chart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # The nondivergence equation on a twice differentiable projected graph -/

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
variable {A : Plane → Coeffs}

private noncomputable def secondForm (A : Plane → Coeffs) (u : Plane → ℝ)
    (x : Plane) : ℝ :=
  ∑ i, ∑ j, A x i j * (fderiv ℝ (fderiv ℝ u) x (frame i) (frame j))

private theorem pointwise_flux {H : Fin 2 → Plane → ℝ} {b : Plane → ℝ}
    (ho : IsOpen V) (hH : ∀ i, ContDiffOn ℝ 1 (H i) V) (hb : ContinuousOn b V)
    (he : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∫ z, pair φ H z) = ∫ z, φ z * b z)
    (hx : x ∈ V) :
    (∑ i, fderiv ℝ (H i) x (frame i)) = - b x := by
  let := planeHaar
  let F (z : Plane) := ∑ i, fderiv ℝ (H i) z (frame i)
  have hc : ContinuousOn F V := continuousOn_finsetSum _ fun i _ ↦
    ((hH i).continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const
  have hz : ∀ᵐ y ∂volume, y ∈ V → F y + b y = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun y ↦ F y + b y) ((hc.add hb).locallyIntegrableOn ho.measurableSet)
    intro φ hφ hφc hφs
    have hh := integral_cutoff_divergence_on_open volume frame ho
      (hφ.of_le (by simp)) hφc hφs hH
    change (∫ z, φ z * F z) = -(∫ z, pair φ H z) at hh
    simp_rw [smul_eq_mul,mul_add]
    rw [integral_add (test_times ho hφ.continuous hφc hφs hc)
      (test_times ho hφ.continuous hφc hφs hb),hh,he φ hφ hφc hφs,neg_add_cancel]
  have had : (fun y ↦ F y + b y) =ᵐ[volume.restrict V] (fun _ ↦ 0) :=
    (ae_restrict_iff' ho.measurableSet).mpr hz
  exact eq_neg_iff_add_eq_zero.mpr
    (Measure.eqOn_of_ae_eq had (hc.add hb) continuousOn_const
      (by rw [ho.interior_eq]; exact subset_closure) hx)

private theorem centered_divergence {b : Plane → ℝ}
    (ho : IsOpen V) (hu : ContDiffOn ℝ 2 u V) (hA : ContDiffOn ℝ 1 A V)
    (hb : ContinuousOn b V) (hx : x ∈ V)
    (he : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∫ z, pair φ (fun i y ↦ contract (A y) (fderiv ℝ u y-fderiv ℝ u x) i) z) =
        ∫ z, φ z * b z) :
    secondForm A u x = - b x := by
  have hd : ContDiffOn ℝ 1 (fderiv ℝ u) V := hu.fderiv_of_isOpen ho (by norm_num)
  have ha (i j : Fin 2) : ContDiffOn ℝ 1 (fun y ↦ A y i j) V :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hA i) j
  let T (j : Fin 2) (y : Plane) := (fderiv ℝ u y - fderiv ℝ u x) (frame j)
  have ht (j : Fin 2) : ContDiffOn ℝ 1 (T j) V :=
    (hd.sub contDiffOn_const).clm_apply contDiffOn_const
  have hp := ho.mem_nhds hx
  have hdT (i j : Fin 2) : fderiv ℝ (T j) x (frame i) =
      fderiv ℝ (fderiv ℝ u) x (frame i) (frame j) := by
    unfold T
    rw [fderiv_clm_apply (c := fun y ↦ fderiv ℝ u y-fderiv ℝ u x) (u := fun _ ↦ frame j) ((hd.contDiffAt hp).differentiableAt_one.sub
      (differentiableAt_const _)) (differentiableAt_const _),
      fderiv_fun_sub (g := fun _ ↦ fderiv ℝ u x) ((hd.contDiffAt hp).differentiableAt_one) (differentiableAt_const _)]
    simp
  refine Eq.trans ?_ (pointwise_flux ho ?_ hb he hx)
  · unfold secondForm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = fderiv ℝ (fun y ↦ ∑ j, A y i j * T j y) x (frame i)
    rw [fderiv_fun_sum (A := fun j y ↦ A y i j * T j y) (fun j _ ↦ ((ha i j).contDiffAt hp).differentiableAt_one.mul
      ((ht j).contDiffAt hp).differentiableAt_one), sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_fun_mul (c := fun y ↦ A y i j) (d := T j) ((ha i j).contDiffAt hp).differentiableAt_one
      ((ht j).contDiffAt hp).differentiableAt_one]
    simp [hdT,show T j x = 0 by simp [T]]
  · exact fun i ↦ ContDiffOn.sum fun j _ ↦ (ha i j).mul (ht j)

omit [FiniteDimensional ℝ E] in
private theorem normal_remainder (h : IsProjectedSurfaceChart S U π₀ V G) (hx : x ∈ V) :
    let N := positionNormal (fderiv ℝ G x) (G x)
    N - fderiv ℝ G x (π₀ N) = G x - fderiv ℝ G x x := by
  have hp (v : Plane) : π₀ (fderiv ℝ G x v) = v :=
    DFunLike.congr_fun (h.regular.2.2 x hx).2.1 v
  simp only [positionNormal,dualTangent,map_sub,map_sum,map_smul,hp,h.2.2.2.1 x hx]
  abel

private noncomputable def graphForce (G : Plane → E) (v : E) (x : Plane) :=
  -⟪v,G x - fderiv ℝ G x x⟫_ℝ / 2

private theorem graph_equation (h : IsProjectedSurfaceChart S U π₀ V G)
    (hw : IsWeakShrinkerChartOn V G) (hg : HolderOrder V (1/2) G 2)
    (v : E) (hx : x ∈ V) :
    secondForm (inverseMetric ∘ fderiv ℝ G) (coordFunction v G) x = graphForce G v x := by
  have hc := hg.classical h.2.1 (by norm_num) (by norm_num)
  have hD : ContDiffOn ℝ 1 (fderiv ℝ G) V := hc.fderiv_of_isOpen h.2.1 (by norm_num)
  have hA : ContDiffOn ℝ 1 (fluxCoeffs G) V := by
    intro y hy
    exact (((flux_smooth (projection_bound h hy).1).of_le (by simp)).comp y
      (hD.contDiffAt (h.2.1.mem_nhds hy))).contDiffWithinAt
  have hb : ContinuousOn (sourceAt π₀ v G x) V := by
    intro y hy
    have hh := (source_holder h (by norm_num) (by norm_num)
      (hg.lower (n := 1) h.2.1 (by norm_num) (by norm_num)) v hx hy).continuousAt (by norm_num)
    exact (hh.comp (f := fun z ↦ (x,z))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have he := centered_divergence h.2.1 (by simpa using coord_smooth hc v) hA hb hx
    (centered_graph_equation h hw v x hx)
  apply mul_left_cancel₀ (areaFactor_pos (projection_bound h hx).1).ne'
  rw [show areaFactor (fderiv ℝ G x) *
      secondForm (inverseMetric ∘ fderiv ℝ G) (coordFunction v G) x =
      secondForm (fluxCoeffs G) (coordFunction v G) x by
        simp only [secondForm,fluxCoeffs,coefficients,Finset.mul_sum,mul_assoc]
        rfl,he]
  dsimp only [sourceAt,graphForce]
  rw [normal_remainder h hx]
  ring

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
