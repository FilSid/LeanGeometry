module

public import LeanGeometry.GMT.QValued.DLSHomogeneityDilation
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Solving the weak Euler equation for a continuous representative -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {x y : Source m} {r R α : ℝ}
local notation "X" => Source m
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "B" => ball x R
local notation "μB" => volume.restrict B

variable {u ψ : Source m → ℝ}
local notation "e" => fun j : Fin m => EuclideanSpace.single j (1:ℝ)

variable {t : ℝ}

/-- An affine dilation about x has the same volume factor as one about zero. -/
theorem dls_integral_dilation (x : X) (u : X → ℝ) (ht : 0 ≤ t) :
    (∫ y, u (x + t • (y-x))) = (t ^ m)⁻¹ * ∫ y, u y := by
  rw [integral_sub_right_eq_self (fun z => u (x + t • z)) x,
    Measure.integral_comp_smul_of_nonneg volume (fun z => u (x + z)) t (hR := ht),
    integral_add_left_eq_self u x,smul_eq_mul,show Module.finrank ℝ X = m by simp [Source]]

theorem dls_inverse_ball_homothety (ht : 1 ≤ t) (hy : y ∈ B) :
    x + t⁻¹ • (y-x) ∈ B := by
  have h₀ := zero_lt_one.trans_le ht
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr h₀.le)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ht)).trans_lt
    ((dist_eq_norm _ _).symm.trans_lt (mem_ball.mp hy))

private theorem dilated_integral (u : X → ℝ) (hs : tsupport ψ ⊆ B) (ht : 1 ≤ t) :
    (∫ y, u y * ψ (x + t • (y-x)) ∂μB) =
      (t ^ m)⁻¹ * ∫ y, u (x + t⁻¹ • (y-x)) * ψ y := by
  have h₀ := zero_lt_one.trans_le ht
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have h := dls_integral_dilation x (fun y => u (x + t⁻¹ • (y-x)) * ψ y) h₀.le
    simpa only [add_sub_cancel_left,inv_smul_smul₀ h₀.ne',add_sub_cancel] using h
  intro y hy
  apply mul_eq_zero_of_right
  apply image_eq_zero_of_notMem_tsupport
  intro h
  apply hy
  simpa only [add_sub_cancel_left,inv_smul_smul₀ h₀.ne',add_sub_cancel] using
    dls_inverse_ball_homothety ht (hs h)

private theorem integrable_test (hu : ContinuousOn u B)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ B) :
    Integrable (fun y => u y * ψ y) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) ?_).mp
  · exact ((hu.mono hs).mul hψ.continuousOn).integrableOn_compact hc
  exact fun y hy => subset_tsupport _ (show y ∈ Function.support ψ from fun hh =>
    hy (mul_eq_zero_of_right _ hh))

/-- Duality against all smooth tests yields pointwise homogeneity throughout
the open ball. No raywise regularity assumptions are required. -/
theorem dls_euler_scalar (hu : Integrable u μB) (hcu : ContinuousOn u B)
    (he : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      (∫ y, u y * fderiv ℝ ψ y (y-x) ∂μB) = -((m:ℝ) + α) * ∫ y, u y * ψ y ∂μB)
    (ht : 1 ≤ t) (hy : y ∈ B) :
    t ^ α * u (x + t⁻¹ • (y-x)) = u y := by
  let v (z : X) := t ^ α * u (x + t⁻¹ • (z-x))
  have h₀ := zero_lt_one.trans_le ht
  have hv : ContinuousOn v B := continuousOn_const.mul
    (hcu.comp (f := fun z => x + t⁻¹ • (z-x)) (by fun_prop)
      fun _ hz => dls_inverse_ball_homothety ht hz)
  have hz : ∀ᵐ z ∂volume, z ∈ B → v z - u z = 0 := by
    apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hv.sub hcu).locallyIntegrableOn measurableSet_ball)
    intro ψ hψ hc hs
    have hh := dls_euler_test_dilation hu he hψ hc hs ht
    rw [dilated_integral u hs ht,Real.rpow_add h₀,Real.rpow_natCast,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z h => mul_eq_zero_of_right (u z) (image_eq_zero_of_notMem_tsupport
          (fun hz => h (hs hz))))] at hh
    have heq : (∫ z, v z * ψ z) = ∫ z, u z * ψ z := by
      unfold v
      simp only [mul_assoc,integral_const_mul]
      rw [← hh]
      field_simp
    simp_rw [smul_eq_mul,Pi.sub_apply,show ∀ a b c : ℝ, a * (b - c) = b * a - c * a
      from fun a b c => by ring]
    rw [integral_sub (integrable_test hv hψ.continuous hc hs)
      (integrable_test hcu hψ.continuous hc hs),heq,sub_self]
  have hae : v =ᵐ[μB] u := (ae_restrict_iff' measurableSet_ball).mpr
    (hz.mono fun z h h' => sub_eq_zero.mp (h h'))
  exact Measure.eqOn_of_ae_eq hae hv hcu (by rw [isOpen_ball.interior_eq]; exact subset_closure) hy

end LeanGeometry.QValued
