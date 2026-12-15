module

public import LeanGeometry.Ilmanen1995.FrozenChartMetric
import all LeanGeometry.Ilmanen1995.SurfaceSmoothingProfiles
import all LeanGeometry.Ilmanen1995.FrozenChartMetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Anisotropic smoothing and the inverse Gram flux -/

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

private noncomputable def Profiles.kernel (L : Plane →L[ℝ] E) (z : Plane) := P.K (‖L z‖^2)

private noncomputable def Profiles.potential (L : Plane →L[ℝ] E) (z : Plane) := P.ψ (‖L z‖^2)

private noncomputable def Profiles.fluxComponent (L : Plane →L[ℝ] E) (i : Fin 2) (z : Plane) :=
  P.b (‖L z‖^2) * coord i z

private noncomputable def Profiles.gradientComponent (L : Plane →L[ℝ] E)
    (i : Fin 2) (z : Plane) := P.b (‖L z‖^2) * ⟪L z,L (frame i)⟫_ℝ

omit [FiniteDimensional ℝ E] in
private theorem smooth_radius :
    ContDiff ℝ ∞ (fun p : (Plane →L[ℝ] E) × Plane ↦ ‖p.1 p.2‖^2) :=
  (contDiff_fst.clm_apply contDiff_snd).norm_sq ℝ

omit [FiniteDimensional ℝ E] in
private theorem Profiles.smooth_kernel :
    ContDiff ℝ ∞ (uncurry (P.kernel (E := E))) := P.hK.comp smooth_radius

omit [FiniteDimensional ℝ E] in
private theorem Profiles.smooth_potential :
    ContDiff ℝ ∞ (uncurry (P.potential (E := E))) := P.hψ.comp smooth_radius

omit [FiniteDimensional ℝ E] in
private theorem Profiles.smooth_gradient (i : Fin 2) :
    ContDiff ℝ ∞ (fun p : (Plane →L[ℝ] E) × Plane ↦ P.gradientComponent p.1 i p.2) :=
  (P.hb.comp smooth_radius).mul ((contDiff_fst.clm_apply contDiff_snd).inner ℝ
    (contDiff_fst.clm_apply contDiff_const))

omit [FiniteDimensional ℝ E] in
private theorem Profiles.smooth_flux (i : Fin 2) (L : Plane →L[ℝ] E) :
    ContDiff ℝ ∞ (P.fluxComponent L i) :=
  (P.hb.comp (L.contDiff.norm_sq ℝ)).mul (coord i).contDiff

omit [FiniteDimensional ℝ E] in
private theorem profile_deriv (L : Plane →L[ℝ] E) {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ)
    (z v : Plane) :
    fderiv ℝ (fun w ↦ χ (‖L w‖^2)) z v =
      deriv χ (‖L z‖^2) * (2*⟪L z,L v⟫_ℝ) := by
  have hd : Differentiable ℝ (fun y : E ↦ χ (‖y‖^2)) := (hc.comp (contDiff_id.norm_sq (E := E) ℝ)).differentiable (by simp)
  rw [show (fun w ↦ χ (‖L w‖^2)) = (fun y : E ↦ χ (‖y‖^2)) ∘ L from rfl,
    fderiv_comp _ (hd _) L.differentiableAt,ContinuousLinearMap.comp_apply,L.fderiv]
  exact fderiv_radiusSq_profile_apply (hc.differentiable (by simp) _) _

omit [FiniteDimensional ℝ E] in
private theorem Profiles.deriv_potential (L : Plane →L[ℝ] E) (z : Plane) (i : Fin 2) :
    fderiv ℝ (P.potential L) z (frame i) = P.gradientComponent L i z := by
  unfold potential gradientComponent
  rw [profile_deriv _ P.hψ,P.gradient]
  ring

omit [FiniteDimensional ℝ E] in
private theorem Profiles.raised_gradient (hl : Injective L) (z : Plane) (i : Fin 2) :
    raised L (fderiv ℝ (P.potential L) z) i = P.fluxComponent L i z := by
  unfold raised fluxComponent
  rw [← raised_gram hl i z,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [P.deriv_potential,gradientComponent]; ring

omit [FiniteDimensional ℝ E] in
private theorem Profiles.divergence (L : Plane →L[ℝ] E) (z : Plane) :
    (∑ i, fderiv ℝ (P.fluxComponent L i) z (frame i)) =
      P.kernel L z - 4*P.kernel L ((2:ℝ) • z) := by
  let s := ‖L z‖^2
  have hf (i : Fin 2) : fderiv ℝ (P.fluxComponent L i) z (frame i) =
      P.b s + (2 * deriv P.b s) * (coord i z * ⟪L z,L (frame i)⟫_ℝ) := by
    have hb : DifferentiableAt ℝ (fun w ↦ P.b (‖L w‖^2)) z :=
      (P.hb.comp (L.contDiff.norm_sq ℝ)).differentiable (by simp) z
    unfold fluxComponent
    rw [fderiv_fun_mul hb (coord i).differentiableAt]
    simp only [add_apply,smul_apply,smul_eq_mul,(coord i).fderiv,
      profile_deriv L P.hb,coord_frame,ite_true]
    unfold s
    ring
  have hs : ∑ i, coord i z * ⟪L z,L (frame i)⟫_ℝ = s := by
    have he : L z = ∑ i, coord i z • L (frame i) := by
      simpa only [map_sum,map_smul] using congrArg L (coord_sum z).symm
    exact (show _ = ⟪L z,∑ i, coord i z • L (frame i)⟫_ℝ by
      rw [inner_sum]; simp only [real_inner_smul_right]).trans
        (by rw [← he,real_inner_self_eq_norm_sq])
  simp_rw [hf]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hs]
  have h2 : ‖L ((2:ℝ) • z)‖^2 = 4*s := by
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by norm_num)]
    unfold s; ring
  unfold kernel
  rw [h2]
  simpa [s,mul_assoc,mul_left_comm,mul_comm] using P.flux s

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
