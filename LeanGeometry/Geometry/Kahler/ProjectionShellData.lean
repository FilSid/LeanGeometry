module

public import LeanGeometry.Geometry.Kahler.ConeAffineFamily
public import LeanGeometry.Geometry.Kahler.ProjectionShell

/-! # Localizing a projection near an ambient point

Record the data used by the mixed-volume argument. The polynomial
relation need only hold on singular points. The inner cutoff and the
projection cutoff are both one near the chosen point, and all relevant
variation of the inner cutoff occurs in a compact regular subset.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Topology
open scoped ContDiff

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n d k : ℕ}

/-- Local projection, polynomial relation and cutoff data at a point
of the ambient space, which need not be regular. -/
@[expose] def HasProjectionShell [ChartedSpace (Fin (n + 1) → ℂ) X]
    (p : Y → Fin d → ℂ) (j : X → Y) (y : Y) (U : Y → Fin n → ℂ) : Prop :=
  Continuous U ∧
  (∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
    ContDiffAt ℂ ω ((U ∘ j) ∘ e.val.symm) z) ∧
  (∃ P : MvPolynomial (Fin n) ℂ, P ≠ 0 ∧
    ∀ z, z ∉ range j → MvPolynomial.eval (U z) P = 0) ∧
  ∃ (ζ : (Fin d → ℂ) → ℝ) (ρ : (Fin n → ℂ) → ℝ) (C : Set X),
    ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ IsCompact (tsupport (ζ ∘ p)) ∧
    (∀ z, ζ z ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ z in 𝓝 y, ζ (p z) = 1) ∧
    ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ z, ρ z ∈ Icc (0 : ℝ) 1) ∧
    (∀ᶠ z in 𝓝 y, ρ (U z) = 1) ∧ IsCompact C ∧
    ∀ x, x ∉ C → ρ (U (j x)) ≠ 0 →
      (∀ᶠ z in 𝓝 (j x), ζ (p z) = 1) ∨ (∀ᶠ z in 𝓝 (j x), ζ (p z) = 0)

/-- Every finite tuple of elements of the coordinate ring defines a
continuous projection whose restriction to the regular charts is
holomorphic. -/
theorem regular_tuple_evaluation [ChartedSpace (Fin n → ℂ) X] {R : Type*}
    [CommRing R] [Algebra ℂ R] (p₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    (χ : Y → R →ₐ[ℂ] ℂ) {p : Y → Fin d → ℂ} (hcoord : ∀ y i, p y i = χ y (p₀ i))
    (j : X → Y) (hp : Continuous p)
    (hchart : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (u : Fin k → R) :
    let U := fun z i ↦ χ z (u i)
    Continuous U ∧ ∀ (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((U ∘ j) ∘ e.val.symm) z := by
  have he (i : Fin k) := regular_evaluation p₀ hgen χ hcoord j hp hchart (u i)
  exact ⟨continuous_pi fun i ↦ (he i).1,
    fun e z hz ↦ contDiffAt_pi.mpr fun i ↦ (he i).2 e z hz⟩

end LeanGeometry.Kahler
