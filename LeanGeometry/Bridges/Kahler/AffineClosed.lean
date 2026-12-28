module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.RingTheory.Adjoin.Basic
import TauCeti.Topology.Algebra.PointTopology.Basic

/-! # Compact support of tests restricted to an affine variety

The given coordinates exhaust the complex points of the coordinate
ring. Evaluation of a generating family has closed image. Thus a test
of compact ambient support still has compact support on the variety,
including its singular points.
-/

public section
namespace LeanGeometry.Kahler

open Set Topology
open scoped TauCeti.PointTopology

variable {Y : Type*} [TopologicalSpace Y] {R : Type*} [CommRing R] [Algebra ℂ R]
    {d : ℕ}

/-- An embedding given by algebra generators is closed when the
assigned complex points exhaust the algebra homomorphisms. -/
theorem isClosedEmbedding_of_affine (p₀ : Fin d → R)
    (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    (χ : Y → R →ₐ[ℂ] ℂ) (hsurj : Function.Surjective χ)
    {p : Y → Fin d → ℂ} (hcoord : ∀ y k, p y k = χ y (p₀ k)) (hp : IsEmbedding p) :
    IsClosedEmbedding p := by
  have hr : range p = range (fun (ξ : R →ₐ[ℂ] ℂ) k ↦ ξ (p₀ k)) := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨χ y, (funext (hcoord y)).symm⟩
    · rintro ⟨ξ, rfl⟩
      obtain ⟨y, rfl⟩ := hsurj ξ
      exact ⟨y, funext (hcoord y)⟩
  refine ⟨hp, ?_⟩
  rw [hr]
  exact (TauCeti.PointTopology.isClosedEmbedding_eval_generators (R := ℂ) hgen).isClosed_range

/-- Pulling a compactly supported ambient test back to the whole
affine variety preserves compact support. -/
theorem isCompact_tsupport_comp_affine (p₀ : Fin d → R)
    (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    (χ : Y → R →ₐ[ℂ] ℂ) (hsurj : Function.Surjective χ)
    {p : Y → Fin d → ℂ} (hcoord : ∀ y k, p y k = χ y (p₀ k)) (hp : IsEmbedding p)
    {E : Type*} [Zero E] {η : (Fin d → ℂ) → E} (hη : HasCompactSupport η) :
    IsCompact (tsupport (η ∘ p)) := by
  have he := isClosedEmbedding_of_affine p₀ hgen χ hsurj hcoord hp
  exact (he.isCompact_preimage hη.isCompact).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_comp_subset_preimage η hp.continuous)

end LeanGeometry.Kahler
