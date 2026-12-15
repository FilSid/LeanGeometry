module

public import LeanGeometry.Ilmanen1995.FrozenSurfaceKernel
import all LeanGeometry.Ilmanen1995.SurfaceSmoothingProfiles
import all LeanGeometry.Ilmanen1995.FrozenChartMetric
import all LeanGeometry.Ilmanen1995.FrozenSurfaceKernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Spatial derivatives of translated and rescaled chart kernels -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

open MeasureTheory
open scoped InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : Plane →L[ℝ] E}

open Huisken1990
variable (P : Profiles)
variable {x y : Plane} {R t : ℝ}

private noncomputable def zoom (t : ℝ) (x y : Plane) : Plane := t⁻¹ • (y-x)

private theorem zoom_smooth (t : ℝ) (x : Plane) : ContDiff ℝ ∞ (zoom t x) :=
  (contDiff_const (c := t⁻¹)).smul (contDiff_id.sub (contDiff_const (c := x)))

private theorem zoom_derivative {g : Plane → ℝ} (hg : Differentiable ℝ g)
    (t : ℝ) (x y v : Plane) :
    fderiv ℝ (g ∘ zoom t x) y v = t⁻¹ * fderiv ℝ g (zoom t x y) v := by
  have hz : HasFDerivAt (zoom t x) (t⁻¹ • ContinuousLinearMap.id ℝ Plane) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul t⁻¹
  rw [((hg _).hasFDerivAt.comp y hz).fderiv,ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]

private theorem zoom_half (t : ℝ) (x y : Plane) :
    zoom (t/2) x y = (2:ℝ) • zoom t x y := by
  rw [zoom,zoom,inv_div,div_eq_mul_inv,mul_smul]

private theorem zoom_support {g : Plane → ℝ} {B : ℝ}
    (hg : ∀ z, B < ‖z‖ → g z = 0) (ht : 0 < t) (x : Plane) :
    tsupport (g ∘ zoom t x) ⊆ Metric.closedBall x (B*t) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  by_contra hn
  rw [Metric.mem_closedBall,dist_eq_norm] at hn
  apply hy
  apply hg
  rw [zoom,norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul]
  exact (lt_div_iff₀ ht).mpr (lt_of_not_ge hn)

omit [FiniteDimensional ℝ E] in
private theorem Profiles.zero_outside {B : ℝ} (hB : 0 < B)
    (hl : ∀ z, ‖z‖ ≤ B*‖L z‖) (z : Plane) (hz : B < ‖z‖) :
    P.kernel L z = 0 ∧ P.potential L z = 0 ∧
      ∀ i, P.gradientComponent L i z = 0 ∧ P.fluxComponent L i z = 0 := by
  have h : 1 < ‖L z‖ := by nlinarith [hl z]
  obtain ⟨h1,h2,h3⟩ := P.outside (‖L z‖^2) (by nlinarith)
  exact ⟨h1,h3,fun i ↦ by simp [gradientComponent,fluxComponent,h2]⟩

private noncomputable def Profiles.scaledKernel (L : Plane →L[ℝ] E)
    (t : ℝ) (x y : Plane) := (t⁻¹)^2 * P.kernel L (zoom t x y)

private noncomputable def Profiles.scaledFlux (L : Plane →L[ℝ] E)
    (t : ℝ) (x : Plane) (i : Fin 2) (y : Plane) :=
  t⁻¹ * P.fluxComponent L i (zoom t x y)

omit [FiniteDimensional ℝ E] in
private theorem Profiles.scaled_divergence (L : Plane →L[ℝ] E) (t : ℝ) (x y : Plane) :
    (∑ i, fderiv ℝ (P.scaledFlux L t x i) y (frame i)) =
      P.scaledKernel L t x y - P.scaledKernel L (t/2) x y := by
  have he (i : Fin 2) :
      fderiv ℝ (P.scaledFlux L t x i) y (frame i) =
        (t⁻¹)^2 * fderiv ℝ (P.fluxComponent L i) (zoom t x y) (frame i) := by
    have hh := (P.smooth_flux i L).differentiable (by simp)
    change fderiv ℝ (t⁻¹ • (P.fluxComponent L i ∘ zoom t x)) y _ = _
    rw [fderiv_const_smul_field,
      Pi.smul_apply,smul_apply,smul_eq_mul,zoom_derivative hh,pow_two,mul_assoc]
  simp_rw [he]
  rw [← Finset.mul_sum,P.divergence,scaledKernel,scaledKernel,zoom_half,inv_div]
  ring

omit [FiniteDimensional ℝ E] in
private theorem Profiles.differential (L : Plane →L[ℝ] E) (t : ℝ) (x y : Plane) (i : Fin 2) :
    fderiv ℝ (P.potential L ∘ zoom t x) y (frame i) =
      t⁻¹ * P.gradientComponent L i (zoom t x y) := by
  have h : Differentiable ℝ (P.potential L) :=
    (P.hψ.comp (L.contDiff.norm_sq ℝ)).differentiable (by simp)
  rw [zoom_derivative h, P.deriv_potential]

omit [FiniteDimensional ℝ E] in
private theorem Profiles.raised_flux (hl : Injective L) (t : ℝ) (x y : Plane) (i : Fin 2) :
    raised L (fderiv ℝ (P.potential L ∘ zoom t x) y) i = P.scaledFlux L t x i y := by
  rw [scaledFlux,← P.raised_gradient hl,raised,raised,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [P.differential,P.deriv_potential]; ring

omit [FiniteDimensional ℝ E] in
private theorem Profiles.support_flux {B : ℝ} (hB : 0 < B)
    (hl : ∀ z, ‖z‖ ≤ B*‖L z‖) (ht : 0 < t) (x : Plane) (i : Fin 2) :
    tsupport (P.scaledFlux L t x i) ⊆ Metric.closedBall x (B*t) := by
  exact zoom_support (g := fun z ↦ t⁻¹ * P.fluxComponent L i z)
    (fun z hz ↦ by rw [(P.zero_outside hB hl z hz).2.2 i |>.2,mul_zero]) ht _

omit [FiniteDimensional ℝ E] in
private theorem Profiles.support_potential {B : ℝ} (hB : 0 < B)
    (hl : ∀ z, ‖z‖ ≤ B*‖L z‖) (ht : 0 < t) (x : Plane) :
    tsupport (P.potential L ∘ zoom t x) ⊆ Metric.closedBall x (B*t) :=
  zoom_support (fun z hz ↦ (P.zero_outside hB hl z hz).2.1) ht _

omit [FiniteDimensional ℝ E] in
private theorem Profiles.support_kernel {B : ℝ} (hB : 0 < B)
    (hl : ∀ z, ‖z‖ ≤ B*‖L z‖) (ht : 0 < t) (x : Plane) :
    tsupport (P.scaledKernel L t x) ⊆ Metric.closedBall x (B*t) :=
  zoom_support (g := fun z ↦ (t⁻¹)^2 * P.kernel L z)
    (fun z hz ↦ by rw [(P.zero_outside hB hl z hz).1,mul_zero]) ht _

omit [FiniteDimensional ℝ E] in
private theorem Profiles.smooth_scaledKernel (L : Plane →L[ℝ] E) (t : ℝ) (x : Plane) :
    ContDiff ℝ ∞ (P.scaledKernel L t x) :=
  contDiff_const.mul ((P.hK.comp (L.contDiff.norm_sq ℝ)).comp (zoom_smooth t x))

omit [FiniteDimensional ℝ E] in
private theorem Profiles.smooth_test (L : Plane →L[ℝ] E) (t : ℝ) (x : Plane) :
    ContDiff ℝ ∞ (P.potential L ∘ zoom t x) :=
  (P.hψ.comp (L.contDiff.norm_sq ℝ)).comp (zoom_smooth t x)

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
