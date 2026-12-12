module

public import LeanGeometry.GMT.QValued.DLSSphereSlicing
public import LeanGeometry.GMT.QValued.DLSRadialEnergy
import LeanGeometry.GMT.QValued.DLSVariationIntegrable
import LeanGeometry.GMT.QValued.DLSApproxDiffEnergy
import LeanGeometry.GMT.QValued.DLSSplitEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Energy of a zero-homogeneous map and short pairs on the sphere

A lower bound follows from slicing the radial extension and dropping its
nonnegative normal energy. This yields the exact energy and makes the
joint short-map estimate available on spherical data.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric Bornology
open scoped Topology ContDiff RealInnerProductSpace ENNReal

variable {m : ℕ} {x : Source m} {r R : ℝ}
local notation "X" => Source m
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "e" => fun j : Fin m => EuclideanSpace.single j (1:ℝ)
attribute [local instance] matchingMetric
variable {n Q : ℕ} {u : (sphere (0:Source m) 1 : Type) → Sym (Source n) Q}
  {B D : ℝ}

theorem HasSphereDirichletEnergy.nonneg (hu : HasSphereDirichletEnergy R u D)
    (hR : 0 ≤ R) : 0 ≤ D := by
  obtain ⟨_,b,_,rfl⟩ := hu
  exact mul_nonneg (by positivity)
    (integral_nonneg fun θ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem HasSphereDirichletEnergy.from_unit (hu : HasSphereDirichletEnergy 1 u B) (r : ℝ) :
    HasSphereDirichletEnergy r u (r^(m-1) / r^2 * B) := by
  obtain ⟨hf,b,hb,rfl⟩ := hu
  exact ⟨hf,b,hb,by simp⟩

theorem HasSphereDirichletEnergy.unique (hu : HasSphereDirichletEnergy r u B)
    (hv : HasSphereDirichletEnergy r u D) : B = D :=
  (hu.1.existsUnique_sphereEnergy r).unique hu hv

variable [NeZero m]

private theorem radial_slice (x : X) (hr : 0 < r) :
    dlsSphereSlice x r (u ∘ dlsDirection x) = u := by
  funext θ
  simp [dlsSphereSlice,dls_direction_polar x hr]

theorem HasDirichletEnergy.sphere_of_radial (hR : 0 < R)
    (h : HasDirichletEnergy (ball x R) (u ∘ dlsDirection x) D) :
    MemSphereSobolev 2 u := by
  obtain ⟨a,L,_,_,hd⟩ := dls_memLp_derivative_labels (Ω := ⟨ball x R,isOpen_ball⟩)
    isBounded_ball h.1
  have : NeBot (ae (volume.restrict (Ioo 0 R))) :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hR)).ne')
  obtain ⟨t,⟨_,ht,_⟩,ht'⟩ := ((dls_sphere_slicing h.1 hd).and
    (ae_restrict_mem measurableSet_Ioo)).exists
  rw [radial_slice x ht'.1] at ht
  exact ht.1

theorem HasDirichletEnergy.radial_lower (hm : 3 ≤ m)
    (h : HasDirichletEnergy (ball x 1) (u ∘ dlsDirection x) D)
    (hb : HasSphereDirichletEnergy 1 u B) : 1 / ((m:ℝ)-2) * B ≤ D := by
  let U : Opens X := ⟨ball x 1,isOpen_ball⟩
  obtain ⟨a,L,_,_,hd⟩ := dls_memLp_derivative_labels (Ω := U) isBounded_ball h.1
  have hi : IntegrableOn (fun y => dlsSheetEnergy (L y)) (ball x 1) :=
    (dls_dirichlet_of_approx (Ω := U) isBounded_ball h.1 hd).1
  have he : D = ∫ y in ball x 1, dlsSheetEnergy (L y) :=
    h.unique (dls_dirichlet_of_approx (Ω := U) isBounded_ball h.1 hd).2
  have hs : (∫ t in Ioo (0:ℝ) 1, t^(m-3)*B) = 1 / ((m:ℝ)-2) * B := by
    rw [integral_mul_const,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le
      zero_le_one,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,one_pow,
      Nat.cast_sub hm]
    norm_num
    left
    ring
  rw [he,dls_integral_ball_spheres hi,← hs]
  apply integral_mono_ae (((show Continuous (fun t : ℝ => t^(m-3)*B) by
    fun_prop).integrableOn_Icc).mono_set Ioo_subset_Icc_self) (dls_integrable_spheres hi).2
  filter_upwards [dls_sphere_slicing h.1 hd,ae_restrict_mem measurableSet_Ioo,
    dls_ae_tangential_energy (Ω := U) isBounded_ball h.1 hd (x := x) (R := 1) Subset.rfl]
      with t ht ht' ht''
  obtain ⟨E,hE,hle⟩ := ht
  rw [radial_slice x ht'.1] at hE
  have hp : t^(m-1) / t^2 = t^(m-3) := by
    rw [show m-1=m-3+2 by omega,pow_add,mul_div_cancel_right₀ _ (pow_ne_zero _ ht'.1.ne')]
  rw [hE.unique (hb.from_unit t),hp,ht''] at hle
  exact hle.trans (sub_le_self _ (mul_nonneg (pow_nonneg ht'.1.le _)
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)))

/-- Equality in the radial comparison computation on the unit ball. -/
theorem HasSphereDirichletEnergy.radial_exact (hm : 3 ≤ m)
    (hu : HasSphereDirichletEnergy 1 u B) (x : X) :
    HasDirichletEnergy (ball x 1) (u ∘ dlsDirection x) (1 / ((m:ℝ)-2) * B) := by
  obtain ⟨E,hE,hle⟩ := hu.radial hm x one_pos
  rw [← le_antisymm hle (hE.radial_lower hm hu)]
  exact hE

theorem HasSphereDirichletEnergy.short_pair {K J : ℕ}
    {G : Sym (Source n) Q → Sym (Source n) K}
    {H : Sym (Source n) Q → Sym (Source n) J}
    (hm : 3 ≤ m) (hu : HasSphereDirichletEnergy 1 u B)
    (hs : ∀ A B, matchingDist (G A) (G B)^2 + matchingDist (H A) (H B)^2 ≤
      matchingDist A B ^ 2) :
    ∃ D₁ D₂, HasSphereDirichletEnergy 1 (G ∘ u) D₁ ∧ HasSphereDirichletEnergy 1 (H ∘ u) D₂ ∧
      D₁ + D₂ ≤ B := by
  obtain ⟨e₁,e₂,he₁,he₂,h⟩ := (hu.radial_exact hm 0).short_pair
    (Ω := ⟨ball 0 1,isOpen_ball⟩) isBounded_ball hs
  change HasDirichletEnergy (ball (0:X) 1) ((G ∘ u) ∘ dlsDirection 0) e₁ at he₁
  change HasDirichletEnergy (ball (0:X) 1) ((H ∘ u) ∘ dlsDirection 0) e₂ at he₂
  obtain ⟨D₁,h₁,_⟩ := (he₁.sphere_of_radial one_pos).existsUnique_sphereEnergy 1
  obtain ⟨D₂,h₂,_⟩ := (he₂.sphere_of_radial one_pos).existsUnique_sphereEnergy 1
  refine ⟨D₁,D₂,h₁,h₂,?_⟩
  have hm' : (2:ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  apply le_of_mul_le_mul_left _ (show 0 < 1 / ((m:ℝ)-2) by positivity)
  rw [mul_add]
  exact (add_le_add (he₁.radial_lower hm h₁) (he₂.radial_lower hm h₂)).trans h

end LeanGeometry.QValued
