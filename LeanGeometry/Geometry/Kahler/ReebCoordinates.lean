module

public import LeanGeometry.Geometry.Kahler.ReebConstants
public import Mathlib.Dynamics.Flow
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin

/-! # Positive homogeneous coordinates for an affine cone

Decompose a finite generating set, discard the scalar components, and
index the remaining components by a single finite set. Evaluation gives
the ambient coordinate scaling and the common zero at the vertex.
-/

public section
namespace LeanGeometry.Kahler.HasReebDecomposition

open Set

variable {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] [IsReduced R]
    {G : Type*} [CommMonoid G] {A : G →* (R →ₐ[ℂ] R)} {δ : ℝ → G}

/-- There is a finite generating set with strictly positive Reeb
weights. All these coordinates vanish at the same fixed point. -/
theorem exists_positive_generators (h : HasReebDecomposition A δ) (o : R →ₐ[ℂ] ℂ)
    (huniq : ∀ ξ : R →ₐ[ℂ] ℂ, (∀ g a, ξ (A g a) = ξ a) → ξ = o) :
    ∃ (d : ℕ) (q₀ : Fin d → R) (β : Fin d → ℝ), Algebra.adjoin ℂ (range q₀) = ⊤ ∧
      (∀ k, 0 < β k) ∧ (∀ k t, A (δ t) (q₀ k) = (Real.exp (β k * t) : ℂ) • q₀ k) ∧
      ∀ k, o (q₀ k) = 0 := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType ℂ R).out
  choose N u α he hn ha hz using fun a ↦ h a
  let J := Σ a : ↥s, Fin (N a.val)
  let I := {p : J // 0 < α p.1.val p.2 ∧ u p.1.val p.2 ≠ 0}
  let e := (Fintype.equivFin I).symm
  let q₀ (k : Fin (Fintype.card I)) := u (e k).val.1.val (e k).val.2
  let β (k : Fin (Fintype.card I)) := α (e k).val.1.val (e k).val.2
  have hp (k) : 0 < β k := (e k).property.1
  have hq (k t) : A (δ t) (q₀ k) = (Real.exp (β k * t) : ℂ) • q₀ k := ha _ _ t
  refine ⟨Fintype.card I, q₀, β, ?_, hp, hq, fun k ↦ h.vertex_eq_zero_of_pos o huniq (hp k) (hq k)⟩
  apply eq_top_iff.mpr
  rw [← hs]
  apply Algebra.adjoin_le
  intro a has
  rw [he a]
  apply Subalgebra.sum_mem
  intro i _
  rcases (hn a i).eq_or_lt with hzero | hpos
  · have hc := h.eq_algebraMap_of_weight_zero o huniq (fun t ↦ hz a i hzero.symm (δ t))
    rw [hc]
    exact Subalgebra.algebraMap_mem _ _
  · by_cases hu : u a i = 0
    · rw [hu]
      exact zero_mem _
    let p : I := ⟨⟨⟨a, has⟩, i⟩, hpos, hu⟩
    apply Algebra.subset_adjoin
    refine ⟨e.symm p, ?_⟩
    unfold q₀
    rw [e.apply_symm_apply]

/-- The same generators realize the ambient flow by diagonal real
dilations, with no initial choice of homogeneous coordinates. -/
theorem exists_positive_coordinates (h : HasReebDecomposition A δ)
    {Y : Type*} [TopologicalSpace Y] (Ψ : Flow ℝ Y) (χ : Y → R →ₐ[ℂ] ℂ) (o : Y)
    (huniq : ∀ ξ : R →ₐ[ℂ] ℂ, (∀ g a, ξ (A g a) = ξ a) → ξ = χ o)
    (hact : ∀ y t a, χ (Ψ t y) a = χ y (A (δ t) a)) :
    ∃ (d : ℕ) (q₀ : Fin d → R) (β : Fin d → ℝ),
      let q := fun y k ↦ χ y (q₀ k)
      Algebra.adjoin ℂ (range q₀) = ⊤ ∧ q o = 0 ∧ (∀ k, 0 < β k) ∧
        ∀ y t k, q (Ψ t y) k = (Real.exp (β k * t) : ℂ) * q y k := by
  obtain ⟨d, q₀, β, hgen, hp, hq, hz⟩ := h.exists_positive_generators (χ o) huniq
  refine ⟨d, q₀, β, hgen, funext hz, hp, ?_⟩
  intro y t k
  simp only [hact, hq, map_smul, smul_eq_mul]

end LeanGeometry.Kahler.HasReebDecomposition
