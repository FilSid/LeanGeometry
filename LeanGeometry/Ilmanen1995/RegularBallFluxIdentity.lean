module

public import LeanGeometry.Ilmanen1995.RadialVariationTests
public import LeanGeometry.Ilmanen1995.CriticalSurfaceDensityEstimate
public import LeanGeometry.Ilmanen1995.RadialTestDivergence
import all LeanGeometry.Ilmanen1995.RadialVariationTests
import all LeanGeometry.Ilmanen1995.MaterialSphereFlux
import all LeanGeometry.Ilmanen1995.ExteriorShellCoarea
import all LeanGeometry.Ilmanen1995.RegularBallSignedCurvature
import all LeanGeometry.Ilmanen1995.CriticalSurfaceDensityEstimate
import all LeanGeometry.Ilmanen1995.SlicewiseGaussianVariation
import all LeanGeometry.Ilmanen1995.RadialTestDivergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Flux identity on almost every sphere of a material annulus -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold unitInterval

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "J°" => Ioo (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)
  [BorelSpace M]

local notation "J" => Ioo (1 : ℝ) 2
local notation "rad" => fun x : M ↦ ‖S.position x-y‖
local notation "shell" => (rad) ⁻¹' J
local notation "outer" => S.position ⁻¹' Metric.closedBall y 2

variable [T2Space M]
  [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Plane) ∞ M]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def radialWork (S : ProperImmersedSurfaceSlice M E) (y : E) (x : M) :=
  2 + ⟪S.meanCurvature x,S.position x-y⟫_ℝ

private noncomputable def ballFlux (S : ProperImmersedSurfaceSlice M E) (y : E) (r : ℝ) :=
  ∫ x in S.position ⁻¹' Metric.closedBall y r, radialWork S y x ∂S.area

omit [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [MeasurableSpace E] [BorelSpace E] [T2Space M] [BorelSpace M] in
private theorem continuous_radialWork : Continuous (radialWork S y) :=
  continuous_const.add (S.continuous_meanCurvature.inner (S.proper.continuous.sub continuous_const))

private noncomputable def ballFluxFor (S : ProperImmersedSurfaceSlice M E) (y : E)
    (μ : Measure M) (r : ℝ) :=
  ∫ x in S.position ⁻¹' Metric.closedBall y r, radialWork S y x ∂μ

omit [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [MeasurableSpace E] [BorelSpace E] in
private theorem ball_flux_layer_for (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    {w : ℝ → ℝ} (hw : Continuous w) :
    IntegrableOn (fun r ↦ w r * ballFluxFor S y μ r) J ∧
    (∫ r in J, w r * ballFluxFor S y μ r) =
      ∫ x, testTail w ((rad) x) * radialWork S y x ∂μ := by
  have hρ : Continuous (rad) := (S.proper.continuous.sub continuous_const).norm
  have hc := S.proper.isCompact_preimage (isCompact_closedBall y 2)
  have hsub : (rad) ⁻¹' Iio 2 ⊆ (outer) := fun _ hx ↦
    Metric.mem_closedBall.mpr ((dist_eq_norm _ _).trans_le (le_of_lt hx))
  have hfi : μ ((rad) ⁻¹' Iio 2) ≠ ⊤ :=
    ne_top_of_le_ne_top (hc.measure_lt_top.ne) (measure_mono hsub)
  have hi : IntegrableOn (radialWork S y) ((rad) ⁻¹' Iio 2) μ :=
    (continuous_radialWork.continuousOn.integrableOn_compact hc).mono_set hsub
  have hb (r : ℝ) : {x | (rad) x ≤ r} = S.position ⁻¹' Metric.closedBall y r := by
    ext x
    simp [Metric.mem_closedBall,dist_eq_norm]
  obtain ⟨hint,he⟩ := integral_test_closed_cuts _ _ hρ.measurable w hw hfi _ hi
  simp_rw [hb] at hint he
  refine ⟨hint,he.symm.trans ?_⟩
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [testTail_zero (not_lt.mp hx),zero_mul]

omit [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [MeasurableSpace E] [BorelSpace E] in
private theorem ball_flux_layer {w : ℝ → ℝ} (hw : Continuous w) :
    IntegrableOn (fun r ↦ w r * ballFlux S y r) J ∧
    (∫ r in J, w r * ballFlux S y r) =
      ∫ x, testTail w ((rad) x) * radialWork S y x ∂S.area := by
  let := S.area_compact_finite
  exact ball_flux_layer_for S.area hw

private theorem test_equality {w : ℝ → ℝ} (hw : Continuous w) (hs : HasCompactSupport w)
    (hJ : tsupport w ⊆ J) :
    (∫ r in J, w r * ballFlux S y r) = ∫ r in J, w r * sphereFlux K r := by
  let := S.area_compact_finite
  let Y := fun z : E ↦ testTail w ‖z-y‖ • (z-y)
  have hY : ContDiff ℝ 1 Y :=
    (radial_test_contDiff hw hs hJ y).smul (contDiff_id.sub contDiff_const)
  have hYc : HasCompactSupport Y := by
    refine (isCompact_closedBall y 2).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ Metric.isClosed_closedBall)
    intro z hz
    by_contra hn
    rw [Metric.mem_closedBall,dist_eq_norm] at hn
    exact hz (by simp only [Y,testTail_zero (not_le.mp hn).le,zero_smul])
  have h0 := (material_integral_flux_zero S Y hY hYc).2
  let f (x : M) := testTail w ((rad) x) * radialWork S y x
  let g (x : M) := w ((rad) x) * ((rad) x * ‖K.gradient x‖^2)
  have he : (∫ x, f x - g x ∂S.area) = 0 := by
    apply Eq.trans _ h0
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      (radial_test_divergence hw hs hJ K x).symm)
  have hρ : Continuous (rad) := (S.proper.continuous.sub continuous_const).norm
  have hgf : Continuous g :=
    (hw.comp hρ).mul (hρ.mul (K.continuous_gradient.norm.pow 2))
  have hgz (x) (hx : x ∉ (shell)) : g x = 0 := by
    have hx0 : w ((rad) x) = 0 := notMem_support.mp fun h ↦ hx (hJ (subset_tsupport w h))
    simp only [g,hx0,zero_mul]
  have hg : Integrable g S.area := by
    apply hgf.integrable_of_hasCompactSupport
    have hc := S.proper.isCompact_preimage (isCompact_closedBall y 2)
    refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
    exact fun x hx ↦ shell_subset_outer (S := S) (y := y) (by_contra fun hn ↦ hx (hgz x hn))
  have hf : Integrable f S.area := by
    apply (((testTail_contDiff hw hs hJ).continuous.comp hρ).mul
      continuous_radialWork).integrable_of_hasCompactSupport
    have hc := S.proper.isCompact_preimage (isCompact_closedBall y 2)
    refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
    intro x hx
    by_contra hn
    rw [mem_preimage,Metric.mem_closedBall,dist_eq_norm] at hn
    exact hx (show testTail w ‖S.position x-y‖ * radialWork S y x = 0 by
      rw [testTail_zero (not_le.mp hn).le,zero_mul])
  rw [integral_sub hf hg] at he
  rw [(ball_flux_layer hw).2,(shell_flux K hw).2,
    setIntegral_eq_integral_of_forall_compl_eq_zero hgz]
  exact sub_eq_zero.mp he

private theorem sphere_flux_ae :
    ∀ᵐ r ∂volume.restrict J, ballFlux S y r = sphereFlux K r := by
  have hi : IntegrableOn (ballFlux S y) J := by
    simpa using (ball_flux_layer (S := S) (y := y) (w := fun _ ↦ 1) continuous_const).1
  have hj : IntegrableOn (sphereFlux K) J := by
    simpa using (shell_flux K (w := fun _ ↦ 1) continuous_const).1
  suffices ∀ᵐ r : ℝ, r ∈ J → (ballFlux S y - sphereFlux K) r = 0 by
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (this.mono fun _ h hr ↦ sub_eq_zero.mp (h hr))
  apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hi.sub hj).locallyIntegrableOn
  intro w hW hC hJ
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := J) (by
    intro r hr
    rw [notMem_support.mp (show r ∉ support w from fun h ↦ hr (hJ (subset_tsupport w h))),
      zero_smul])]
  simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
  rw [integral_sub (ball_flux_layer hW.continuous).1 (shell_flux K hW.continuous).1,
    test_equality K hW.continuous hC hJ,sub_self]

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
