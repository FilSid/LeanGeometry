module

import LeanGeometry.Geometry.Kahler.ReebEmbedding
import LeanGeometry.Geometry.Kahler.ConeAffineFamily
import Mathlib.Util.AssertNoSorry

/-! The positive coordinates provide both backward contraction and
homogeneous defining functions for the regular locus. -/

open LeanGeometry.Kahler KAWA Topology Set Filter
open scoped ContDiff

variable {R : Type*} [CommRing R] [Algebra ℂ R] [IsReduced R]
    {G : Type*} [CommMonoid G] {A : G →* (R →ₐ[ℂ] R)} {δ : ℝ → G}
    {Y : Type*} [TopologicalSpace Y] {X : Type*} [TopologicalSpace X]
    {n : ℕ} [ChartedSpace (Fin n → ℂ) X]

example (h : HasReebDecomposition A δ)
    (Ψ : Flow ℝ Y) (χ : Y → R →ₐ[ℂ] ℂ) (o : Y)
    (huniq : ∀ ξ : R →ₐ[ℂ] ℂ, (∀ g a, ξ (A g a) = ξ a) → ξ = χ o)
    (hact : ∀ y t a, χ (Ψ t y) a = χ y (A (δ t) a))
    {m : ℕ} (p₀ : Fin m → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    {p : Y → Fin m → ℂ} (hcoord : ∀ y k, p y k = χ y (p₀ k))
    (hp : IsEmbedding p) (j : X → Y)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (Φ : Flow ℝ X) (hequiv : ∀ t x, j (Φ t x) = Ψ t (j x))
    (hsmooth : range j = {y |
      (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
        Algebra.smoothLocus ℂ R}) :
    (∀ y, Tendsto (fun t ↦ Ψ t y) atBot (𝓝 o)) ∧
    ∃ (N : ℕ) (H : Y → Fin N → ℂ) (α : Fin N → ℝ),
      Continuous H ∧ (∀ y, H y ≠ 0 ↔ y ∈ range j) ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target →
        ContDiffAt ℂ ω ((H ∘ j) ∘ e.val.symm) z) ∧
      ∀ x t k, H (j (Φ t x)) k = (Real.exp (α k * t) : ℂ) * H (j x) k := by
  obtain ⟨d, q₀, β, hg, hq, hz, hb, hs, hh⟩ :=
    h.exists_positive_embedding Ψ χ o huniq hact p₀ hgen hcoord hp j ha
  refine ⟨fun y ↦ Ψ.tendsto_vertex (j := id) hq.isInducing hz hb hs y, ?_⟩
  exact Ψ.exists_homogeneous_family_of_smoothLocus Φ j hequiv hs hq.continuous hh
    q₀ hg χ (fun _ _ ↦ rfl) hsmooth

assert_no_sorry LeanGeometry.Kahler.HasReebDecomposition.exists_positive_embedding
