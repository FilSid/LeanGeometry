module

public import LeanGeometry.Ilmanen1995.ExteriorShellCoarea
import all LeanGeometry.Ilmanen1995.ExteriorShellCoarea

/-! # Signed flux on the exterior radial kernel -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)
    [BorelSpace M] [T2Space M]

local notation "J" => Ioo (1:ℝ) 2
local notation "rad" => fun x : M ↦ ‖S.position x-y‖
local notation "shell" => (rad) ⁻¹' J
local notation "outer" => S.position ⁻¹' Metric.closedBall y 2

omit [T2Space M] [FiniteDimensional ℝ E] in
private theorem signed_coarea {f : M → ℝ} (hf : Measurable f)
    (hi : IntegrableOn (fun x ↦ f x * ‖K.gradient x‖) (shell) S.area) :
    IntegrableOn (fun r ↦ ∫ x, f x ∂K.exteriorSlice r) J ∧
    (∫ r in J, ∫ x, f x ∂K.exteriorSlice r) = ∫ x in (shell), f x * ‖K.gradient x‖ ∂S.area := by
  have hi' : IntegrableOn (fun x ↦ |f x| * ‖K.gradient x‖) (shell) S.area := by
    simpa only [IntegrableOn,abs_mul,abs_norm] using hi.abs
  have hplus : IntegrableOn (fun x ↦ (f x + |f x|) * ‖K.gradient x‖) (shell) S.area := by
    simp only [add_mul]
    exact hi.add hi'
  have hfa : Measurable (fun x ↦ |f x|) := by simpa only [Real.norm_eq_abs] using hf.norm
  obtain ⟨ha,ha',ha''⟩ := shell_integral K (fun x ↦ f x + |f x|) (hf.add hfa)
    (fun x ↦ neg_le_iff_add_nonneg'.mp (neg_le_abs (f x))) hplus
  obtain ⟨hb,hb',hb''⟩ := shell_integral K _ hfa (fun x ↦ abs_nonneg _) hi'
  have he : (fun r ↦ ∫ x, f x ∂K.exteriorSlice r) =ᵐ[volume.restrict J]
      (fun r ↦ (∫ x, f x + |f x| ∂K.exteriorSlice r) - ∫ x, |f x| ∂K.exteriorSlice r) := by
    filter_upwards [ha,hb] with r hfr hgr
    rw [← integral_sub hfr hgr]
    simp
  refine ⟨(ha'.sub hb').congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub ha' hb',ha'',hb'']
  simp only [add_mul]
  rw [integral_add hi hi',add_sub_cancel_right]

private noncomputable def exteriorPair (Y : E → E) (x : M) : ℝ :=
  ⟪K.gradient x,Y (S.position x)⟫_ℝ / ‖K.gradient x‖

omit [T2Space M] [BorelSpace M] [FiniteDimensional ℝ E] in
private theorem weighted_exteriorPair (Y : E → E) (x : M) :
    exteriorPair K Y x * ‖K.gradient x‖ = ⟪K.gradient x,Y (S.position x)⟫_ℝ := by
  by_cases h : K.gradient x = 0
  · simp [exteriorPair,h]
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)

private theorem shell_exterior_flux {U : Set M} (hU : MeasurableSet U)
    {Y : E → E} (hY : Continuous Y) {w : ℝ → ℝ} (hw : Continuous w) :
    IntegrableOn (fun r ↦ w r * ∫ x in U, exteriorPair K Y x ∂K.exteriorSlice r) J ∧
    (∫ r in J, w r * ∫ x in U, exteriorPair K Y x ∂K.exteriorSlice r) =
      ∫ x in (shell), w ((rad) x) * ⟪K.gradient x,Y (S.position x)⟫_ℝ ∂S.area.restrict U := by
  let f (x : M) := w ((rad) x) * U.indicator (exteriorPair K Y) x
  let g (x : M) := w ((rad) x) * ⟪K.gradient x,Y (S.position x)⟫_ℝ
  have hr : Continuous (rad) := (S.proper.continuous.sub continuous_const).norm
  have hp := K.continuous_gradient.inner (𝕜 := ℝ) (hY.comp S.proper.continuous)
  have hm : Measurable f := (hw.comp hr).measurable.mul
    ((hp.measurable.div K.continuous_gradient.norm.measurable).indicator hU)
  have he : (fun x ↦ f x * ‖K.gradient x‖) = U.indicator g := by
    funext x
    by_cases hx : x ∈ U
    · simp only [f,g,indicator_of_mem hx,mul_assoc,weighted_exteriorPair]
    · simp [f,hx]
  have hi : IntegrableOn (fun x ↦ f x * ‖K.gradient x‖) (shell) S.area := by
    rw [he]
    exact (shell_continuous_integrable ((hw.comp hr).mul hp)).indicator hU
  have hL : (fun r ↦ ∫ x, f x ∂K.exteriorSlice r) =
      (fun r ↦ w r * ∫ x in U, exteriorPair K Y x ∂K.exteriorSlice r) := by
    funext r
    exact (shell_integral_radial_mul_ae K w (U.indicator (exteriorPair K Y)) r).trans
      (congrArg (w r * ·) (integral_indicator hU))
  obtain ⟨hj,hj'⟩ := signed_coarea K hm hi
  rw [hL] at hj hj'
  rw [he,integral_indicator hU,Measure.restrict_comm hU] at hj'
  exact ⟨hj,hj'⟩

end ProperImmersedSurfaceSlice
end LeanGeometry.Ilmanen1995
