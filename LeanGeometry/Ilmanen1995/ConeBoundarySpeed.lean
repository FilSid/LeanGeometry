module

public import LeanGeometry.Ilmanen1995.ConeProjectionLength
public import LeanGeometry.Ilmanen1995.RegularBallBoundaryMajorant
import all LeanGeometry.Ilmanen1995.MaterialRadialCurvatureMajorant
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Bounding the conormal flux by spherical speed -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory NormedSpace Set Topology
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A conormal direction sees at most the full transverse velocity. -/
public theorem conormal_flux_le_curve_radial_speed {γ : ℝ → E} {t : ℝ} {x g : E}
    (hγ : DifferentiableAt ℝ γ t) (hx : γ t ≠ x) (hv : deriv γ t ≠ 0)
    (hg : ⟪g,deriv γ t⟫_ℝ = 0) :
    |⟪g,γ t - x⟫_ℝ| / (‖g‖ * ‖γ t - x‖^2) * ‖deriv γ t‖ ≤
      ‖deriv (fun z ↦ normalize (γ z - x)) t‖ := by
  by_cases hzero : g = 0
  · simp [hzero]
  let T := normalize (deriv γ t)
  let u := normalize (γ t - x)
  let c := ⟪u,T⟫_ℝ
  have hu : ‖u‖ = 1 := norm_normalize (sub_ne_zero.mpr hx)
  have hT : ‖T‖ = 1 := norm_normalize hv
  have ho : ⟪g,T⟫_ℝ = 0 := by simp only [T, NormedSpace.normalize,real_inner_smul_right,hg,mul_zero]
  have hs : ‖u - c • T‖ ^ 2 = 1-c^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,hu,hT,Real.norm_eq_abs,mul_one,sq_abs]
    unfold c
    ring
  have h := abs_real_inner_le_norm g (u - c • T)
  rw [inner_sub_right, real_inner_smul_right, ho,mul_zero,sub_zero] at h
  rw [norm_deriv_curve_radial_projection hγ hx hv]
  change _ ≤ _ * Real.sqrt (1-c^2)
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]
  have h₁ := norm_pos_iff.mpr hzero
  have h₂ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have h₃ := norm_pos_iff.mpr hv
  have hu' : |⟪g,u⟫_ℝ| = ‖γ t - x‖⁻¹ * |⟪g,γ t - x⟫_ℝ| := by
    unfold u
    rw [NormedSpace.normalize,real_inner_smul_right,
      abs_mul,abs_of_pos (inv_pos.mpr h₂)]
  rw [hu'] at h
  field_simp at h ⊢
  linarith

namespace ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  {S : ProperImmersedSurfaceSlice M E} {y : E}

/-- The coarea gradient is orthogonal to the actual ambient tangent of
any regular sphere phase, evaluated at the same material point. -/
public theorem RadialCoareaKernel.inner_deriv_eq_zero_of_sphere
    (K : S.RadialCoareaKernel y 1) {j : ℕ} {p : M} (hp : p ∈ (S.charts j).source)
    {ψ : ℝ → Plane} {γ : ℝ → E} {s r : ℝ} (hψ : ContDiffAt ℝ 2 ψ s)
    (hAt : ψ s = S.charts j p)
    (hPath : (fun t ↦ S.position (S.inverse j (ψ t))) =ᶠ[𝓝 s] γ)
    (hr : 1 < r) (hSphere : ∀ᶠ t in 𝓝 s, ‖γ t-y‖ = r) :
    ⟪K.gradient p,deriv γ s⟫_ℝ = 0 := by
  let X := S.position ∘ S.inverse j
  let f := fun z ↦ smoothAnnularRadius (X z-y)
  have hz : ψ s ∈ (S.charts j).target := hAt.symm ▸ (S.charts j).map_source hp
  have hInv : S.inverse j (ψ s) = p := by rw [S.inverse_eq j hz,hAt,(S.charts j).left_inv hp]
  have hd : DifferentiableAt ℝ X (ψ s) :=
    ((S.smooth j).differentiableOn (by decide)).differentiableAt
      ((S.charts j).open_target.mem_nhds hz)
  have hχ := (hψ.differentiableAt (by decide)).hasDerivAt
  have hvel : deriv γ s = fderiv ℝ X (ψ s) (deriv ψ s) :=
    hPath.deriv_eq.symm.trans ((hd.hasFDerivAt.comp_hasDerivAt s hχ).deriv)
  have he := K.chart_gradient_one j (ψ s) hz
  rw [hInv] at he
  have hi : Injective (fderiv ℝ X (ψ s)) := S.injective_chartDerivative hz
  rw [he,hvel]
  refine ((Huisken1990.chartGradient_spec_basis std X f (ψ s) hi).2 (deriv ψ s)).trans ?_
  have hdf : DifferentiableAt ℝ f (ψ s) :=
    (contDiff_smoothAnnularRadius (n := 1)).differentiable one_ne_zero _ |>.comp _
      (hd.sub_const y)
  have hconstant : f ∘ ψ =ᶠ[𝓝 s] fun _ ↦ r := by
    filter_upwards [hPath,hSphere] with t ht ht'
    change smoothAnnularRadius (S.position (S.inverse j (ψ t))-y) = r
    rw [ht,smoothAnnularRadius_eq_norm _ (ht'.symm ▸ hr.le),ht']
  exact (hdf.hasFDerivAt.comp_hasDerivAt s hχ).unique
    ((hasDerivAt_const s r).congr_of_eventuallyEq hconstant)

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
