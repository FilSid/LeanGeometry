module

public import LeanGeometry.Geometry.Kahler.AmbientMixed
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Extension of integral identities to all ambient matrix tests

The real tests imply integrability and equality on their complex span.
One can then test the given potentials with arbitrary ordered matrices,
including the elementary coordinate matrices. No linearity of the
integral on nonintegrable functions is used.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix MeasureTheory Set
open scoped Manifold ContDiff

variable {X : Type*} [MeasurableSpace X]

private theorem integral_eq_on_span (μ : Measure X) (f ψ : X → ℝ)
    {ι : Type*} (D : ι → X → ℝ)
    (h : ∀ i, Integrable (fun x ↦ f x * D i x) μ ∧ Integrable (fun x ↦ ψ x * D i x) μ ∧
      (∫ x, f x * D i x ∂μ) = ∫ x, ψ x * D i x ∂μ)
    (F : X → ℂ) (hF : F ∈ Submodule.span ℂ (range (fun i ↦ fun x ↦ (D i x : ℂ)))) :
    Integrable (fun x ↦ (f x : ℂ) * F x) μ ∧ Integrable (fun x ↦ (ψ x : ℂ) * F x) μ ∧
      (∫ x, (f x : ℂ) * F x ∂μ) = ∫ x, (ψ x : ℂ) * F x ∂μ := by
  let P (G : X → ℂ) := Integrable (fun x ↦ (f x : ℂ) * G x) μ ∧
    Integrable (fun x ↦ (ψ x : ℂ) * G x) μ ∧
    (∫ x, (f x : ℂ) * G x ∂μ) = ∫ x, (ψ x : ℂ) * G x ∂μ
  refine Submodule.span_induction (p := fun G _ ↦ P G) ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨i, rfl⟩
    obtain ⟨hf, hψ, he⟩ := h i
    unfold P
    simp only [← Complex.ofReal_mul, integral_complex_ofReal]
    exact ⟨hf.ofReal, hψ.ofReal, congrArg Complex.ofReal he⟩
  · simp [P]
  · rintro G H _ _ ⟨hf, hψ, he⟩ ⟨hf', hψ', he'⟩
    unfold P
    simp only [Pi.add_apply, mul_add]
    refine ⟨hf.add hf', hψ.add hψ', ?_⟩
    rw [integral_add hf hf', integral_add hψ hψ', he, he']
  · rintro c G _ ⟨hf, hψ, he⟩
    have hm (a : X → ℝ) : (fun x ↦ (a x : ℂ) * (c • G) x) =
        fun x ↦ c * ((a x : ℂ) * G x) := funext fun _ ↦ mul_left_comm _ _ _
    unfold P
    rw [hm f, hm ψ, integral_const_mul, integral_const_mul, he]
    exact ⟨hf.const_mul c, hψ.const_mul c, rfl⟩

variable {n d : ℕ} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X]
local notation "W" => (Fin d → ℂ)
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- Integrability and equality against squared linear projections imply
the same statements for all complex matrix tuples. -/
theorem integral_ambientMixedDensity_eq (μ : Measure X) (w A : ↥(closedForms (n + 1) X))
    (p : X → W)
    (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target → ContDiffAt ℂ ω (p ∘ e.val.symm) z)
    (f ψ : X → ℝ)
    (h : ∀ a : Fin n → W,
      let u := fun y ↦ Matrix.of a *ᵥ p y
      let g := smoothProjectionSq u (contDiffAt_linear_projection p hp a)
      let D := mixedDensity w (Fin.cons A (fun i ↦ ddC _ X (g i)))
      Integrable (fun x ↦ f x * D x) μ ∧ Integrable (fun x ↦ ψ x * D x) μ ∧
      (∫ x, f x * D x ∂μ) = ∫ x, ψ x * D x ∂μ)
    (B : Fin n → Mat) :
    Integrable (fun x ↦ (f x : ℂ) * ambientMixedDensity w A p B x) μ ∧
    Integrable (fun x ↦ (ψ x : ℂ) * ambientMixedDensity w A p B x) μ ∧
    (∫ x, (f x : ℂ) * ambientMixedDensity w A p B x ∂μ) =
      ∫ x, (ψ x : ℂ) * ambientMixedDensity w A p B x ∂μ :=
  integral_eq_on_span μ f ψ
    (fun a : Fin n → W ↦ mixedDensity w (Fin.cons A (fun i ↦ ddC _ X (smoothProjectionSq
      (fun y ↦ Matrix.of a *ᵥ p y) (contDiffAt_linear_projection p hp a) i))))
    h _ (ambientMixedDensity_mem_span w A p hp B)

end LeanGeometry.Kahler
