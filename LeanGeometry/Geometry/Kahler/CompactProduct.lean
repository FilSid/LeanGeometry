module

public import LeanGeometry.Geometry.Kahler.HolomorphicProduct
public import LeanGeometry.Geometry.Kahler.RicciShrinker

/-! # The zero-dimensional Gaussian product -/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X]

private theorem productMatrix_zero_left (B : Matrix (Fin n) (Fin n) ℂ) :
    productMatrix (Equiv.emptySum (Fin 0) (Fin n)).symm B = B := by
  ext i j
  rfl

/-- Adjoining the zero-dimensional Euclidean factor gives a holomorphic
product isometry with second projection `id`. -/
theorem IsHolomorphicProduct.zero_left (w : ↥(closedForms n X)) :
    ∃ (σ : Fin n ≃ Fin 0 ⊕ Fin n) (φ : X ≃ₜ V(0) × X),
      IsHolomorphicProduct w w σ φ ∧ ∀ x, (φ x).2 = x := by
  let φ := (Homeomorph.uniqueProd V(0) X).symm
  refine ⟨(Equiv.emptySum (Fin 0) (Fin n)).symm, φ, ?_, fun _ ↦ rfl⟩
  intro e g z hz hg
  have hcoords : productCoordinates (Equiv.emptySum (Fin 0) (Fin n)).symm φ e g =
      g.val ∘ e.val.symm := by
    funext y i
    rfl
  change e.val.symm z ∈ g.val.source at hg
  change ContDiffAt ℂ ω (productCoordinates _ φ e g) z ∧ _
  rw [hcoords, productMatrix_zero_left]
  exact ⟨chart_change_contDiffAt e g hz hg, metricMatrix_change w e g hz hg⟩

variable [T3Space X] {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

/-- The compact case of Xu–Zhang Theorem 1.2 with `k = 0`. The second
factor is `X` with its original form, potential, and shrinker scale. -/
theorem IsKahlerRicciShrinker.compact_product [CompactSpace X]
    (hs : IsKahlerRicciShrinker w f a)
    (hr : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (σ : Fin n ≃ Fin 0 ⊕ Fin n) (φ : X ≃ₜ V(0) × X),
      IsHolomorphicProduct w w σ φ ∧ (∀ x, (φ x).2 = x) ∧ CompactSpace X ∧
      ∃ hn : IsKahlerRicciShrinker w f a, ∀ (g : Chart n X) z,
        z ∈ g.val.target → ∀ v : V(n),
          0 ≤ hn.positive.ricci.val g z ![v, Complex.I • v] := by
  obtain ⟨σ, φ, hp, hφ⟩ := IsHolomorphicProduct.zero_left w
  exact ⟨σ, φ, hp, hφ, inferInstance, hs, hr⟩

end LeanGeometry.Kahler
