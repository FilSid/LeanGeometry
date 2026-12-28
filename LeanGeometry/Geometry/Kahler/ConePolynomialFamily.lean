module

public import LeanGeometry.Geometry.Kahler.ConeEquations
public import LeanGeometry.Geometry.Complex.ClosedForms
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Homogeneous defining functions on the regular locus

Holomorphicity of the ambient coordinates on the regular locus suffices
for holomorphicity of all the reweighted polynomial equations. The same
tuple extends continuously to the ambient space and vanishes precisely
on the complementary locus.
-/

public section
namespace Flow

open KAWA MvPolynomial Set
open scoped ContDiff

variable {d : ℕ}

private theorem polynomial_contDiff (p : MvPolynomial (Fin d) ℂ) :
    ContDiff ℂ ω (fun x ↦ eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact contDiff_const
  | add p q hp hq =>
    simp only [_root_.map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (contDiff_apply ℂ (fun _ ↦ ℂ) i)

/-- Starting with arbitrary polynomial equations for the complement
of the regular locus, produce a single homogeneous defining tuple. -/
theorem exists_homogeneous_family {Y : Type*} [TopologicalSpace Y]
    {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    (Ψ : Flow ℝ Y) (Φ : Flow ℝ X) (j : X → Y) (hequiv : ∀ t x, j (Φ t x) = Ψ t (j x))
    {q : Y → Fin d → ℂ} {β : Fin d → ℝ}
    (hscale : ∀ y t k, q (Ψ t y) k = (Real.exp (β k * t) : ℂ) * q y k)
    (hq : Continuous q)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((q ∘ j) ∘ e.val.symm) z)
    {ι : Type*} [Fintype ι] (h : ι → MvPolynomial (Fin d) ℂ)
    (heq : ∀ y, y ∈ range j ↔ ∃ i, eval (q y) (h i) ≠ 0) :
    ∃ (N : ℕ) (H : Y → Fin N → ℂ) (α : Fin N → ℝ),
      Continuous H ∧ (∀ y, H y ≠ 0 ↔ y ∈ range j) ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target →
        ContDiffAt ℂ ω ((H ∘ j) ∘ e.val.symm) z) ∧
      ∀ x t k, H (j (Φ t x)) k = (Real.exp (α k * t) : ℂ) * H (j x) k := by
  have hi : IsInvariant Ψ (range j) := by
    rintro t _ ⟨x, rfl⟩
    exact ⟨Φ t x, hequiv t x⟩
  obtain ⟨N, P, α, hP, hα⟩ := Ψ.exists_homogeneous_equations hscale hi h heq
  let H (y : Y) (i : Fin N) := eval (q y) (P i)
  refine ⟨N, H, α, continuous_pi fun i ↦ (polynomial_contDiff (P i)).continuous.comp hq, ?_, ?_, ?_⟩
  · intro y
    rw [hP, Function.ne_iff]
    rfl
  · intro e z hz
    exact contDiffAt_pi.mpr fun i ↦ (polynomial_contDiff (P i)).contDiffAt.comp z (ha e z hz)
  · intro x t k
    rw [hequiv]
    exact hα (j x) t k

end Flow
