module

public import LeanGeometry.GMT.QValued.DLSRadialComparison
public import LeanGeometry.GMT.QValued.DLSRadialExact
import LeanGeometry.GMT.QValued.DLSVariationIntegrable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Vanishing of the normal derivative of the radial extension

The integrated lower bound from slicing agrees exactly with the upper
bound for homogeneous extension, leaving zero normal energy.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff Topology

variable {m n Q : ℕ} [NeZero m]
local notation "X" => Source m
local notation "S" => (sphere (0 : X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
open TopologicalSpace
open scoped RealInnerProductSpace NNReal
attribute [local instance] matchingMetric
local notation "Y" => Source n
local notation "Z" => Sym (Source n) Q
local notation "𝔹" => ball (0:X) 1
local notation "𝒰" => Opens.mk (ball (0:X) 1) isOpen_ball
local notation "μB" => volume.restrict (ball (0:X) 1)
variable {g : sphere (0:Source m) 1 → Sym (Source n) Q}
    {A : Source m → Fin Q → Source n}
    {L : Source m → Fin Q → Source m →L[ℝ] Source n}

private theorem slice_lift (g : S → Z) {t : ℝ} (ht : 0 < t) :
    dlsSphereSlice 0 t (g ∘ dlsDirection 0) = g := by
  funext θ
  simp only [dlsSphereSlice,Function.comp_apply,dls_direction_polar _ ht θ]

private theorem angular_lower (hm : 3 ≤ m) {G : ℝ} (hG : HasSphereDirichletEnergy 1 g G)
    (hd : ∀ᵐ x ∂μB, HasApproxQFDerivAt (g ∘ dlsDirection 0) (A x) (L x) x) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), t^(m-3) * G ≤ dlsTangentialEnergy 0 t L := by
  have h := hG.1.radial (by omega) (IsDLSShell.ball (0:X) one_pos) (Or.inl hm)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,dls_sphere_slicing h hd] with t ht he
  obtain ⟨D,hD,hD'⟩ := he
  rw [slice_lift _ ht.1] at hD
  have hp : t^(m-1) / t^2 = t^(m-3) := by
    rw [show m-1=m-3+2 by omega,pow_add,mul_div_cancel_right₀ _ (pow_ne_zero _ ht.1.ne')]
  rwa [hD.unique (hG.from_unit t),hp] at hD'

theorem dls_radial_normal_zero (hm : 3 ≤ m) {G : ℝ} (hG : HasSphereDirichletEnergy 1 g G)
    (hd : ∀ᵐ x ∂μB, HasApproxQFDerivAt (g ∘ dlsDirection 0) (A x) (L x) x) :
    ∀ᵐ x ∂μB, ∀ i, L x i x = 0 := by
  have hD := hG.radial_exact hm 0
  have hi : IntegrableOn (fun y => dlsSheetEnergy (L y)) 𝔹 :=
    (dls_dirichlet_of_approx (Ω:=𝒰) isBounded_ball hD.1 hd).1
  have he : HasDirichletEnergy 𝔹 (g ∘ dlsDirection 0)
      (∫ y in 𝔹, dlsSheetEnergy (L y)) :=
    (dls_dirichlet_of_approx (Ω:=𝒰) isBounded_ball hD.1 hd).2
  have hn : IntegrableOn (fun y => dlsNormalEnergy 0 y (L y)) 𝔹 :=
    integrableOn_dlsNormalEnergy (Ω:=𝒰) isBounded_ball hD.1 hd 0
  have hsub := hi.fun_sub hn
  have hlow : 1 / ((m:ℝ)-2) * G ≤ (∫ y in 𝔹, dlsSheetEnergy (L y)) -
      ∫ y in 𝔹, dlsNormalEnergy 0 y (L y) := by
    have ht : (∫ t in Ioo (0:ℝ) 1, t^(m-3)) = 1/((m:ℝ)-2) := by
      rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
        integral_pow,zero_pow (Nat.succ_ne_zero _),one_pow,sub_zero,Nat.cast_sub hm]
      norm_num
      ring
    rw [← integral_sub hi hn,dls_integral_ball_spheres hsub,← ht,← integral_mul_const]
    exact integral_mono_ae (((continuous_pow _).mul continuous_const).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self) (dls_integrable_spheres hsub).2 (angular_lower hm hG hd)
  have hz : 0 ≤ᵐ[μB] fun y => dlsNormalEnergy 0 y (L y) :=
    .of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have heq := hD.unique he
  have hzero : (∫ y in 𝔹, dlsNormalEnergy 0 y (L y)) = 0 :=
    le_antisymm (by linarith only [heq,hlow]) (integral_nonneg_of_ae hz)
  have hzn := (integral_eq_zero_iff_of_nonneg_ae hz hn).mp hzero
  filter_upwards [hzn] with y hy
  intro i
  have hi : ‖L y i (dlsRadialUnit 0 y)‖^2 ≤ 0 :=
    (Finset.single_le_sum (f := fun k => ‖L y k (dlsRadialUnit 0 y)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hy
  have he' : L y i (dlsRadialUnit 0 y) = 0 := norm_eq_zero.mp (by nlinarith)
  by_cases hy' : y = 0
  · simp [hy']
  simp only [dlsRadialUnit,sub_zero,map_smul] at he'
  exact (smul_eq_zero.mp he').resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hy'))

end LeanGeometry.QValued
