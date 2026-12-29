module

public import LeanGeometry.Geometry.Kahler.SubmersionGradientFrame
public import LeanGeometry.Geometry.Kahler.HarmonicBochner

/-! # The second Bochner argument in the proof of Xu–Zhang Theorem 1.2

The statement is local on the total space. It uses neither the soliton
equation nor completeness and applies to any flat coordinate patch.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex
open scoped Manifold ContDiff RealInnerProductSpace

local notation "V(" k ")" => (Fin k → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] {w : ↥(closedForms n X)}
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

/-- Bochner applied separately to the real and imaginary coordinate
functions makes the lift of the standard orthonormal frame parallel. -/
theorem IsPositiveForm.exists_parallel_frame_of_holomorphic_submersion
    (hw : IsPositiveForm w)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v, 0 ≤ hw.ricci.val e z ![v, I • v])
    (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hiso : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let D := fderiv ℂ (Z ∘ e.val.symm) z
      ∃ H : Set V(n), (∀ u v, v ∈ H → realMetricPairing (w.val e z) (T u) (T v) =
        ⟪euclideanModelEquiv d (D u), euclideanModelEquiv d (D v)⟫) ∧
        Set.SurjOn D H Set.univ) :
    ∃ s r : Fin d → FunR,
      (∀ x i, Z x i = (s i x : ℂ) + I * (r i x : ℂ)) ∧
      (∀ i (e : Chart n X) z, z ∈ e.val.target →
        hw.chartGradient (r i) e z = I • hw.chartGradient (s i) e z) ∧
      (∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
        chartRealCovDeriv w e (hw.chartRealGradient (s i) e) y v = 0) ∧
      (∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
        chartRealCovDeriv w e (hw.chartRealGradient (r i) e) y v = 0) ∧
      (∀ i j x, hw.gradientPair (s i) (s j) x = if i = j then 1 else 0) ∧
      (∀ i j x, hw.gradientPair (r i) (r j) x = if i = j then 1 else 0) ∧
      (∀ i j x, hw.gradientPair (s i) (r j) x = 0) ∧
      ∀ i (e : Chart n X) z, z ∈ e.val.target →
        fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient (s i) e z) = Pi.single i 1 := by
  obtain ⟨s, r, hZ, hI, hss, hrr, hsr, hdZ⟩ :=
    hw.exists_gradient_frame_of_holomorphic_submersion Z hh hiso
  refine ⟨s, r, hZ, hI, ?_, ?_, hss, hrr, hsr, hdZ⟩
  · intro i e y hy v
    have h := hw.chartRealCovDeriv_gradient_eq_zero_of_re_holomorphic (s i)
      (fun x ↦ Z x i) (fun e z hz ↦ contDiffAt_pi.mp (hh e z hz) i)
      (fun x ↦ by rw [hZ]; simp) ⟨1, fun x ↦ by simpa [hw.gradientPair_self] using hss i i x⟩ hR e hy
    rw [h]
    rfl
  intro i e y hy v
  have h := hw.chartRealCovDeriv_gradient_eq_zero_of_re_holomorphic (r i)
    (fun x ↦ -I * Z x i) (fun e z hz ↦ contDiffAt_const.mul (contDiffAt_pi.mp (hh e z hz) i))
    (fun x ↦ by rw [neg_mul, Complex.neg_re, I_mul_re, neg_neg, hZ]; simp)
    ⟨1, fun x ↦ by simpa [hw.gradientPair_self] using hrr i i x⟩ hR e hy
  rw [h]
  rfl

end LeanGeometry.Kahler
