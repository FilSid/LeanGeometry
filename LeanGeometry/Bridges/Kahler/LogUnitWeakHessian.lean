module

public import LeanGeometry.Geometry.Kahler.CircleReductionJacobian
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeakRicci
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Analytic.Constructions
import LeanGeometry.Geometry.Complex.LogJacobian

/-! # The weak complex Hessian of the logarithm of a holomorphic unit

Multiplication by the holomorphic Jacobian preserves the unit condition.
The logarithm of its squared modulus contributes zero to the pairing with
the complex Hessian of a compactly supported test.
-/

public section
namespace LeanGeometry.Kahler

open KAWA
open scoped Manifold ContDiff

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

/-- The product of an analytic unit and the complex Jacobian of a local
biholomorphism is an analytic unit with pluriharmonic log squared modulus. -/
theorem analyticAt_mul_det_fderiv_localDDC {A : V → V} {h : V → ℂ} {z : V}
    (hA : IsLocalDiffeomorphAt 𝓘(ℂ, V) 𝓘(ℂ, V) ω A z)
    (hh : AnalyticAt ℂ h z) (hn : h z ≠ 0) :
    let k := fun a ↦ h a * (fderiv ℂ A a).toLinearMap.det
    AnalyticAt ℂ k z ∧ k z ≠ 0 ∧ localDDC (fun a ↦ Real.log (Complex.normSq (k a))) z = 0 := by
  intro k
  have hi := hA.isInvertible_mfderiv (by simp)
  rw [mfderiv_eq_fderiv] at hi
  have hd := contDiffAt_det_fderiv hA.contMDiffAt.contDiffAt
  have hj := det_fderiv_ne_zero hi
  simp only [LinearMap.det_toMatrix'] at hd hj
  have hk : AnalyticAt ℂ k z := hh.mul hd.analyticAt
  have hne : k z ≠ 0 := mul_ne_zero hn hj
  exact ⟨hk, hne, extDeriv_dC_log_normSq_zero hk.contDiffAt hne⟩

end LeanGeometry.Kahler

namespace LeanGeometry.Kahler

open MeasureTheory KAWA Complex Set
open scoped Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

/-- A real correction which is locally the logarithm of the squared modulus of a
holomorphic unit pairs to zero with the complex Hessian of the test. The unit
may depend on the point. -/
theorem integral_mul_localDDC_eq_zero_of_locally_log_normSq {u φ : V → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hu : ∀ a ∈ tsupport φ, ∃ k : V → ℂ, AnalyticAt ℂ k a ∧ k a ≠ 0 ∧
      u =ᶠ[𝓝 a] fun b ↦ Real.log (normSq (k b))) (v r : V) :
    Integrable (fun z ↦ u z * localDDC φ z ![v,r]) ∧
    (∫ z, u z * localDDC φ z ![v,r]) = 0 := by
  let U := {a | ContDiffAt ℝ 2 u a}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ ha ↦ ha.eventually (by simp)
  have hs : tsupport φ ⊆ U := by
    intro a ha
    obtain ⟨k, hk, hn, he⟩ := hu a ha
    exact ((contDiffAt_log_normSq hk.contDiffAt hn).congr_of_eventuallyEq he).of_le
      (m := 2) (by simp)
  have hd : ContDiffOn ℝ 2 u U := fun _ ha ↦ ha.contDiffWithinAt
  obtain ⟨hi, -, he⟩ := integral_mul_localDDC_of_contDiffOn ho hd hφ hc hs v r
  have hzero (a : V) : φ a * localDDC u a ![v,r] = 0 := by
    by_cases ha : a ∈ tsupport φ
    · obtain ⟨k, hk, hn, he⟩ := hu a ha
      have hz : localDDC u a = 0 :=
        (localDDC_congr he).trans (extDeriv_dC_log_normSq_zero hk.contDiffAt hn)
      simp [hz]
    · simp [image_eq_zero_of_notMem_tsupport ha]
  refine ⟨hi, he.trans ?_⟩
  simp only [hzero, integral_zero]

/-- A local logarithmic correction preserves the weak pairing, even if the
identity of potentials holds only almost everywhere on the test support. -/
theorem integral_mul_localDDC_eq_of_ae_locally_log_normSq {f g u φ : V → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hu : ∀ a ∈ tsupport φ, ∃ k : V → ℂ, AnalyticAt ℂ k a ∧ k a ≠ 0 ∧
      u =ᶠ[𝓝 a] fun b ↦ Real.log (normSq (k b)))
    (he : ∀ᵐ a, a ∈ tsupport φ → g a = f a + u a)
    (v r : V) (hi : Integrable (fun z ↦ f z * localDDC φ z ![v,r])) :
    Integrable (fun z ↦ g z * localDDC φ z ![v,r]) ∧
    (∫ z, g z * localDDC φ z ![v,r]) = ∫ z, f z * localDDC φ z ![v,r] := by
  obtain ⟨hl, hzero⟩ := integral_mul_localDDC_eq_zero_of_locally_log_normSq hφ hc hu v r
  have h : (fun z ↦ g z * localDDC φ z ![v,r]) =ᵐ[volume]
      fun z ↦ f z * localDDC φ z ![v,r] + u z * localDDC φ z ![v,r] := by
    filter_upwards [he] with z hz
    by_cases hs : z ∈ tsupport φ
    · rw [hz hs, add_mul]
    · have hd : z ∉ tsupport (fderiv ℝ φ) := fun h ↦ hs (tsupport_fderiv_subset ℝ h)
      simp [localDDC, extDeriv_dC_eq hφ.contDiffAt, leviValue, fderiv_of_notMem_tsupport ℝ hd]
  refine ⟨(hi.add hl).congr h.symm, ?_⟩
  rw [integral_congr_ae h, integral_add hi hl, hzero, add_zero]

/-- A holomorphic unit contributes zero to the weak complex Hessian.
It suffices to assume analyticity and nonvanishing on the support of the test. -/
theorem integral_log_normSq_mul_localDDC_eq_zero {k : V → ℂ} {φ : V → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hk : ∀ z ∈ tsupport φ, AnalyticAt ℂ k z ∧ k z ≠ 0) (v r : V) :
    Integrable (fun z ↦ Real.log (normSq (k z)) * localDDC φ z ![v,r]) ∧
    (∫ z, Real.log (normSq (k z)) * localDDC φ z ![v,r]) = 0 :=
  integral_mul_localDDC_eq_zero_of_locally_log_normSq (u := fun b ↦ Real.log (normSq (k b)))
    hφ hc (fun a ha ↦ ⟨k, (hk a ha).1, (hk a ha).2, .rfl⟩) v r

/-- Adding the logarithm of the squared modulus of a holomorphic unit preserves
the weak pairing. The identity of potentials need only hold almost everywhere
on the support of the test. -/
theorem integral_mul_localDDC_eq_of_ae_log_normSq {f g : V → ℝ} {k : V → ℂ} {φ : V → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hk : ∀ z ∈ tsupport φ, AnalyticAt ℂ k z ∧ k z ≠ 0)
    (he : ∀ᵐ a, a ∈ tsupport φ → g a = f a + Real.log (normSq (k a)))
    (v r : V) (hi : Integrable (fun z ↦ f z * localDDC φ z ![v,r])) :
    Integrable (fun z ↦ g z * localDDC φ z ![v,r]) ∧
    (∫ z, g z * localDDC φ z ![v,r]) = ∫ z, f z * localDDC φ z ![v,r] :=
  integral_mul_localDDC_eq_of_ae_locally_log_normSq (u := fun b ↦ Real.log (normSq (k b)))
    hφ hc (fun a ha ↦ ⟨k, (hk a ha).1, (hk a ha).2, .rfl⟩) he v r hi

end LeanGeometry.Kahler
