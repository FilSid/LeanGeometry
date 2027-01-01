module

public import LeanGeometry.Ilmanen1995.SlicewiseArea
public import LeanGeometry.Ilmanen1995.WeakAreaBlowup
public import LeanGeometry.Ilmanen1995.CompactSurfaceGenus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # A stationary plane for the two misprints in Ilmanen (1995), p. 21

The flow is restricted to the observation interval [0,1). The endpoint is regular.
We compute the area from the native Gram determinant, including at time zero.
-/

noncomputable section
namespace LeanGeometry.Ilmanen1995.StationaryPlane

open MeasureTheory Set Huisken1990 Function Filter Metric
open scoped Manifold ContDiff ENNReal Topology
local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "IP" => 𝓘(ℝ, P)
local notation "IE" => 𝓘(ℝ, E)
local notation "IR" => 𝓘(ℝ, ℝ)

@[expose] public def inclusion : P →L[ℝ] E :=
  LinearMap.toContinuousLinearMap (⟨⟨fun p ↦ !₂[p.1,p.2,0], by
    intro x y; ext i; fin_cases i <;> simp⟩, by
    intro a x; ext i; fin_cases i <;> simp⟩ : P →ₗ[ℝ] E)

@[expose] public def flow (w : ℝ × P) : E := inclusion w.2

public theorem injective : Injective inclusion := by
  intro p q h
  exact Prod.ext (congrArg (fun v : E ↦ v 0) h) (congrArg (fun v : E ↦ v 1) h)

public theorem proper : IsProperMap inclusion := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨inclusion.continuous, fun K hK ↦ ?_⟩
  let proj := fun z : E ↦ (z 0, z 1)
  have hp : Continuous proj := (PiLp.continuous_apply _ _ _).prodMk (PiLp.continuous_apply _ _ _)
  exact (hK.image hp).of_isClosed_subset (hK.isClosed.preimage inclusion.continuous)
    (fun x hx ↦ ⟨inclusion x, hx, rfl⟩)

public theorem smooth : ContMDiffOn ((IR).prod IP) IE ∞ flow (Ico (0:ℝ) 1 ×ˢ univ) :=
  ((contMDiff_iff_contDiff.mpr inclusion.contDiff).comp contMDiff_snd).contMDiffOn

public theorem immersion (x : P) : Injective (mfderiv IP IE inclusion x) := by
  rw [mfderiv_eq_fderiv, inclusion.hasFDerivAt.fderiv]
  exact injective

private theorem derivative : fderiv ℝ inclusion = fun _ ↦ inclusion :=
  funext fun _ ↦ inclusion.hasFDerivAt.fderiv

public theorem stationary (s : ℝ) (x : P) : HasDerivAt (fun u ↦ flow (u,x))
    (materialImmersionMeanCurvature (fun w ↦ flow (s,w)) x) s := by
  have hz : materialImmersionMeanCurvature inclusion x = 0 := by
    change chartMeanCurvatureVector inclusion (![(1,0),(0,1)] : Fin 2 → P) x = 0
    simp [chartMeanCurvatureVector, derivative]
  change HasDerivAt (fun _ ↦ inclusion x) (materialImmersionMeanCurvature inclusion x) s
  rw [hz]
  exact hasDerivAt_const _ _

public theorem density (p : P) :
    surfaceDensity inclusion (![(1,0),(0,1)] : Fin 2 → P) p = 1 := by
  simp only [surfaceDensity, derivative, Matrix.det_fin_two, Matrix.gram_apply, PiLp.inner_apply,
    Fin.sum_univ_succ, Real.inner_apply]
  norm_num [inclusion]

public theorem area {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : smoothFlowArea flow smooth s = volume := by
  have hh := smoothFlowArea_spec flow smooth hs (0,0)
  change (smoothFlowArea flow smooth s).restrict univ =
    ((volume.restrict (univ : Set P)).withDensity (fun z ↦ ENNReal.ofReal
      (surfaceDensity inclusion (![(1,0),(0,1)] : Fin 2 → P) z))).map id at hh
  simpa [density] using hh

@[expose] public def mass := (volume : Measure P).map inclusion

private theorem distance_sq (p : P) (z : E) :
    ‖inclusion p - z‖ ^ 2 = ‖Complex.measurableEquivRealProd.symm p - (⟨z 0,z 1⟩ : ℂ)‖ ^ 2 +
        (z 2)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change _ = (p.1 - z 0) * (p.1 - z 0) + (p.2 - z 1) * (p.2 - z 1) + _
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, inclusion, Real.norm_eq_abs, add_assoc, ← sq]

private theorem projected_ball (z : E) {r : ℝ} (hr : 0 < r) :
    volume (Complex.measurableEquivRealProd.symm ⁻¹' ball (⟨z 0,z 1⟩ : ℂ) r) =
      ENNReal.ofReal (Real.pi * r^2) := by
  rw [Complex.volume_preserving_equiv_real_prod.symm.measure_preimage
    measurableSet_ball.nullMeasurableSet, Complex.volume_ball,
    ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr.le, mul_comm]
  rw [show Real.pi = (NNReal.pi : ℝ) by rfl, ENNReal.ofReal_coe_nnreal]

private theorem project_subset (z : E) {r : ℝ} (hr : 0 < r) :
    inclusion ⁻¹' ball z r ⊆ Complex.measurableEquivRealProd.symm ⁻¹' ball (⟨z 0,z 1⟩ : ℂ) r := by
  intro p hp
  rw [mem_preimage, mem_ball, dist_eq_norm] at hp ⊢
  have ht := pow_lt_pow_left₀ hp (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [distance_sq] at ht
  exact lt_of_pow_lt_pow_left₀ 2 hr.le ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt ht)

public theorem ball_mass (p : P) {r : ℝ} (hr : 0 < r) :
    mass (ball (inclusion p) r) = ENNReal.ofReal (Real.pi * r^2) := by
  rw [mass, Measure.map_apply inclusion.continuous.measurable measurableSet_ball,
    ← projected_ball (inclusion p) hr]
  apply congrArg volume
  refine Set.Subset.antisymm (project_subset _ hr) ?_
  intro q hq
  rw [mem_preimage, mem_ball, dist_eq_norm] at hq ⊢
  apply lt_of_pow_lt_pow_left₀ 2 hr.le
  rw [distance_sq, show inclusion p 2 = 0 from rfl, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero]
  exact pow_lt_pow_left₀ hq (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)

public theorem initial_bound (z : E) (r : ℝ) (hr : 0 < r) :
    (∫⁻ w in ball z r, (Nat.card ↥((fun x ↦ flow (0,x)) ⁻¹' {w}) : ℝ≥0∞) ∂μHE[2]) ≤
      ENNReal.ofReal (1 * Real.pi * r^2) := by
  have ht : (0:ℝ) ∈ Ico 0 1 := by norm_num
  have h := (smoothFlowArea_eq_lintegral_fiber_card flow smooth ht immersion proper).2.2
  rw [← h _ measurableSet_ball, area ht, one_mul, ← projected_ball z hr]
  exact measure_mono (project_subset z hr)

end LeanGeometry.Ilmanen1995.StationaryPlane
