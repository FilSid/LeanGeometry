module

public import LeanGeometry.Geometry.Kahler.ReebCoordinates
public import LeanGeometry.Geometry.Complex.ClosedForms
public import Mathlib.Topology.Maps.Basic
import LeanGeometry.Geometry.Kahler.ConeAffineFamily
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Replacing affine coordinates by positive homogeneous coordinates

Start from any generating coordinates that embed the ambient space and
restrict to holomorphic functions on the regular locus. Regularity passes
to the new generators. The old coordinates are polynomial functions of
the new ones, so the new coordinate map is again an embedding.
-/

public section
namespace LeanGeometry.Kahler.HasReebDecomposition

open Set Topology
open scoped ContDiff

variable {R : Type*} [CommRing R] [Algebra ℂ R] [IsReduced R]
    {G : Type*} [CommMonoid G] {A : G →* (R →ₐ[ℂ] R)} {δ : ℝ → G}
    {Y : Type*} [TopologicalSpace Y] {X : Type*} [TopologicalSpace X]
    {n : ℕ} [ChartedSpace (Fin n → ℂ) X]

/-- Obtain a finite positive homogeneous presentation with the original
topology and holomorphic chart restrictions. Neither homogeneity nor
vanishing at the vertex is needed for the original coordinates. -/
theorem exists_positive_embedding (h : HasReebDecomposition A δ)
    (Ψ : Flow ℝ Y) (χ : Y → R →ₐ[ℂ] ℂ) (o : Y)
    (huniq : ∀ ξ : R →ₐ[ℂ] ℂ, (∀ g a, ξ (A g a) = ξ a) → ξ = χ o)
    (hact : ∀ y t a, χ (Ψ t y) a = χ y (A (δ t) a))
    {m : ℕ} (p₀ : Fin m → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    {p : Y → Fin m → ℂ} (hcoord : ∀ y k, p y k = χ y (p₀ k))
    (hp : IsEmbedding p) (j : X → Y)
    (ha : ∀ (e : KAWA.Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z) :
    ∃ (d : ℕ) (q₀ : Fin d → R) (β : Fin d → ℝ),
      let q := fun y k ↦ χ y (q₀ k)
      Algebra.adjoin ℂ (range q₀) = ⊤ ∧ IsEmbedding q ∧ q o = 0 ∧ (∀ k, 0 < β k) ∧
      (∀ y t k, q (Ψ t y) k = (Real.exp (β k * t) : ℂ) * q y k) ∧
      ∀ (e : KAWA.Chart n X) z, z ∈ e.val.target →
        ContDiffAt ℂ ω ((q ∘ j) ∘ e.val.symm) z := by
  have : Algebra.FiniteType ℂ R := by
    refine Algebra.FiniteType.iff_quotient_mvPolynomial''.mpr ⟨m, MvPolynomial.aeval p₀, ?_⟩
    rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range, hgen]
  obtain ⟨d, q₀, β, hq, hz, hb, hs⟩ := h.exists_positive_coordinates Ψ χ o huniq hact
  let q (y : Y) (k : Fin d) := χ y (q₀ k)
  have hr (k : Fin d) := regular_evaluation p₀ hgen χ hcoord j hp.continuous ha (q₀ k)
  have hc : Continuous q := continuous_pi fun k ↦ (hr k).1
  refine ⟨d, q₀, β, hq, ?_, hz, hb, hs, fun e z he ↦ contDiffAt_pi.mpr fun k ↦ (hr k).2 e z he⟩
  choose P hP using fun i ↦ exists_polynomial_evaluation q₀ hq χ (q := q) (fun _ _ ↦ rfl) (p₀ i)
  let F (z : Fin d → ℂ) (i : Fin m) := MvPolynomial.eval z (P i)
  have hF : Continuous F := continuous_pi fun i ↦ (P i).continuous_eval
  have he : F ∘ q = p := funext fun y ↦ funext fun i ↦ ((hcoord y i).trans (hP i y)).symm
  exact IsEmbedding.of_comp hc hF (he.symm ▸ hp)

end LeanGeometry.Kahler.HasReebDecomposition
