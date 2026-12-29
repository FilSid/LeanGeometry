module

public import LeanGeometry.Geometry.Kahler.SubmersionRegular

/-! # Uniqueness of the affine descended flow -/

public section
namespace LeanGeometry.Kahler

open KAWA Function Set
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X]

/-- Surjectivity makes the diagonal flow the unique flow descending a
homogeneous gradient flow. The same flow has holomorphic germs. -/
theorem IsPositiveForm.existsUnique_diagonal_descended_flow
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w)
    {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {Z : X → V(d)} (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hh : ContMDiff I(n) I(d) ω Z) (honto : Surjective Z) (c : Fin d → ℂ)
    (hwgt : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient f e z) i =
        c i * Z (e.val.symm z) i) :
    ∃! Ψ : Flow ℝ V(d), (∀ t x, Z (Φ t x) = Ψ t (Z x)) ∧
      (∀ t y i, Ψ t y i = Complex.exp (c i * t) * y i) ∧
      ∀ t y, HasHolomorphicGerm id (Ψ t) y := by
  refine ⟨diagonalFlow c, ⟨hw.diagonalFlow_equivariant_of_gradient Φ hγ hh c hwgt,
    fun _ _ _ ↦ rfl, diagonalFlow_hasHolomorphicGerm c⟩, ?_⟩
  intro Ψ hΨ
  apply Flow.ext
  intro t y
  obtain ⟨x, rfl⟩ := honto y
  exact (hΨ.1 t x).symm.trans (hw.diagonalFlow_equivariant_of_gradient Φ hγ hh c hwgt t x)

/-- The full regular-value locus is preserved by any flow on the base. -/
theorem isInvariant_regularValues_id {Z : X → V(d)}
    (hh : ContMDiff I(n) I(d) ω Z)
    (hs : ∀ x, Surjective (mfderiv I(n) I(d) Z x)) (Ψ : Flow ℝ V(d)) :
    IsInvariant Ψ (regularValues n d Z id) := by
  rw [regularValues_id_eq_univ hh hs]
  intro t y _
  exact mem_univ _

end LeanGeometry.Kahler
