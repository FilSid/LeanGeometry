module

public import LeanGeometry.Geometry.Kahler.ConeAffineEquations
public import LeanGeometry.Geometry.Kahler.ConePolynomialFamily
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Regular evaluations and homogeneous equations of the singular locus

Regular functions are continuous on the ambient space and holomorphic in
each regular chart when the given algebra generators have these properties.
No choice of equations for the singular locus is necessary.
-/

public section

open KAWA LeanGeometry.Kahler Set
open scoped ContDiff

variable {d n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    {Y : Type*} [TopologicalSpace Y] {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X]

namespace LeanGeometry.Kahler

/-- Transfer regularity from the chosen algebra generators to evaluation
of any element of the coordinate ring. -/
theorem regular_evaluation (q₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range q₀) = ⊤)
    (χ : Y → R →ₐ[ℂ] ℂ) {q : Y → Fin d → ℂ} (hcoord : ∀ y k, q y k = χ y (q₀ k))
    (j : X → Y) (hq : Continuous q)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((q ∘ j) ∘ e.val.symm) z)
    (a : R) :
    Continuous (fun y ↦ χ y a) ∧ ∀ (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω (((fun y ↦ χ y a) ∘ j) ∘ e.val.symm) z := by
  have h : a ∈ Algebra.adjoin ℂ (range q₀) := by rw [hgen]; exact Algebra.mem_top
  induction h using Algebra.adjoin_induction with
  | mem a hmem =>
    obtain ⟨k, rfl⟩ := hmem
    rw [show (fun y ↦ χ y (q₀ k)) = (fun y ↦ q y k) from funext fun y ↦ (hcoord y k).symm]
    exact ⟨(continuous_apply k).comp hq, fun e z hz ↦ contDiffAt_pi.mp (ha e z hz) k⟩
  | algebraMap r =>
    simp only [AlgHom.commutes]
    exact ⟨continuous_const, fun _ _ _ ↦ contDiffAt_const⟩
  | add _ _ _ _ hu hv =>
    simp only [map_add]
    exact ⟨hu.1.add hv.1, fun e z hz ↦ (hu.2 e z hz).add (hv.2 e z hz)⟩
  | mul _ _ _ _ hu hv =>
    simp only [map_mul]
    exact ⟨hu.1.mul hv.1, fun e z hz ↦ (hu.2 e z hz).mul (hv.2 e z hz)⟩

end LeanGeometry.Kahler

/-- The smooth locus of the coordinate ring supplies a homogeneous
defining tuple for the singular set, holomorphic along the regular locus.
The coordinate weights can be arbitrary real numbers. -/
theorem Flow.exists_homogeneous_family_of_smoothLocus
    (Ψ : Flow ℝ Y) (Φ : Flow ℝ X) (j : X → Y) (hequiv : ∀ t x, j (Φ t x) = Ψ t (j x))
    {q : Y → Fin d → ℂ} {β : Fin d → ℝ}
    (hscale : ∀ y t k, q (Ψ t y) k = (Real.exp (β k * t) : ℂ) * q y k)
    (hq : Continuous q)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((q ∘ j) ∘ e.val.symm) z)
    (q₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range q₀) = ⊤)
    (χ : Y → R →ₐ[ℂ] ℂ) (hcoord : ∀ y k, q y k = χ y (q₀ k))
    (hsmooth : range j = {y |
      (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
        Algebra.smoothLocus ℂ R}) :
    ∃ (N : ℕ) (H : Y → Fin N → ℂ) (α : Fin N → ℝ),
      Continuous H ∧ (∀ y, H y ≠ 0 ↔ y ∈ range j) ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target →
        ContDiffAt ℂ ω ((H ∘ j) ∘ e.val.symm) z) ∧
      ∀ x t k, H (j (Φ t x)) k = (Real.exp (α k * t) : ℂ) * H (j x) k := by
  obtain ⟨N, h, heq⟩ := exists_equations_of_smoothLocus q₀ hgen χ hcoord j hsmooth
  exact Ψ.exists_homogeneous_family Φ j hequiv hscale hq ha h heq
