module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.FiniteType
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Jacobson.Ring

/-! # Weight zero on an affine cone with a unique fixed point

Take the limit of each complex character on the negative Reeb orbit.
Nonnegative weights give a limit on every regular function, and the
limit is again a character. Triviality of the torus action on the
weight-zero summands makes it fixed. Separation by complex points
then gives constancy in the reduced coordinate ring.
-/

public section
namespace LeanGeometry.Kahler

open Filter
open scoped Topology

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Complex points separate elements of a reduced finite type complex
algebra. Every maximal ideal is the kernel of a complex character. -/
theorem eq_of_complex_characters [Algebra.FiniteType ℂ R] [IsReduced R] {a b : R}
    (h : ∀ χ : R →ₐ[ℂ] ℂ, χ a = χ b) : a = b := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℂ)
  apply sub_eq_zero.mp
  change a - b ∈ (⊥ : Ideal R)
  rw [← Ideal.radical_bot_of_isReduced, Ideal.radical_eq_jacobson]
  apply Ideal.mem_sInf.mpr
  rintro I ⟨_, hI⟩
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ I)
  let f : (R ⧸ I) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply f.injective
  rw [map_zero, map_sub, map_sub]
  exact sub_eq_zero.mpr (h (f.comp (Ideal.Quotient.mkₐ ℂ I)))

variable {G : Type*} [CommMonoid G]

/-- Every regular function is a finite sum of components with
nonnegative Reeb weights, and a component of weight zero is fixed
by the whole torus. No condition on the dimension of weight zero
is included. The algebra action is written on functions. -/
@[expose] def HasReebDecomposition (A : G →* (R →ₐ[ℂ] R)) (δ : ℝ → G) : Prop :=
  ∀ a : R, ∃ (N : ℕ) (u : Fin N → R) (β : Fin N → ℝ),
    a = ∑ i, u i ∧ (∀ i, 0 ≤ β i) ∧
    (∀ i t, A (δ t) (u i) = (Real.exp (β i * t) : ℂ) • u i) ∧
    ∀ i, β i = 0 → ∀ g, A g (u i) = u i

namespace HasReebDecomposition

variable {A : G →* (R →ₐ[ℂ] R)} {δ : ℝ → G}

private theorem tendsto_zero (χ : R →ₐ[ℂ] ℂ) {a : R} {b : ℝ} (hb : 0 < b)
    (ha : ∀ t, A (δ t) a = (Real.exp (b * t) : ℂ) • a) :
    Tendsto (fun t ↦ χ (A (δ t) a)) atBot (𝓝 0) := by
  have hr := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hb).mpr tendsto_id)
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  simpa only [ha, map_smul, smul_eq_mul, Function.comp_apply, id_eq, Complex.ofReal_zero,
    zero_mul] using hc.mul_const (χ a)

private theorem translated_limit (h : HasReebDecomposition A δ) (χ : R →ₐ[ℂ] ℂ) (a : R) :
    ∃ c : ℂ, ∀ g, Tendsto (fun t ↦ χ (A (δ t) (A g a))) atBot (𝓝 c) := by
  obtain ⟨N, u, β, ha, hn, hs, hz⟩ := h a
  let c (i : Fin N) : ℂ := if β i = 0 then χ (u i) else 0
  refine ⟨∑ i, c i, fun g ↦ ?_⟩
  simp only [ha, map_sum]
  apply tendsto_finsetSum
  intro i _
  rcases (hn i).eq_or_lt with he | hp
  · simp only [hz i he.symm, c, ite_eq_left he.symm]
    exact tendsto_const_nhds
  · rw [show c i = 0 from ite_eq_right hp.ne']
    apply tendsto_zero χ hp
    intro t
    rw [← AlgHom.mul_apply, ← map_mul, mul_comm (δ t) g, map_mul, AlgHom.mul_apply,
      hs i, map_smul]

/-- Evaluation on every backward orbit converges to the value at the
unique fixed complex point. The projection to weight zero is obtained
by taking limits of the algebra homomorphisms. -/
theorem tendsto_character (h : HasReebDecomposition A δ) (o : R →ₐ[ℂ] ℂ)
    (huniq : ∀ ξ : R →ₐ[ℂ] ℂ, (∀ g a, ξ (A g a) = ξ a) → ξ = o)
    (χ : R →ₐ[ℂ] ℂ) (a : R) :
    Tendsto (fun t ↦ χ (A (δ t) a)) atBot (𝓝 (o a)) := by
  choose L hL using h.translated_limit χ
  have hlim (x : R) : Tendsto (fun t ↦ χ (A (δ t) x)) atBot (𝓝 (L x)) := by
    simpa only [map_one, AlgHom.one_apply] using hL x 1
  let ξ : R →ₐ[ℂ] ℂ := {
    toFun := L
    map_zero' := by
      apply tendsto_nhds_unique (hlim 0)
      simp only [map_zero]
      exact tendsto_const_nhds
    map_one' := by
      apply tendsto_nhds_unique (hlim 1)
      simp only [map_one]
      exact tendsto_const_nhds
    map_add' := fun x y ↦ by
      apply tendsto_nhds_unique (hlim (x + y))
      simp only [map_add]
      exact (hlim x).add (hlim y)
    map_mul' := fun x y ↦ by
      apply tendsto_nhds_unique (hlim (x * y))
      simp only [map_mul]
      exact (hlim x).mul (hlim y)
    commutes' := fun c ↦ by
      apply tendsto_nhds_unique (hlim (algebraMap ℂ R c))
      simp only [AlgHom.commutes]
      exact tendsto_const_nhds }
  have he := huniq ξ (fun g x ↦ tendsto_nhds_unique (hlim (A g x)) (hL x g))
  rw [← he]
  exact hlim a

/-- A function of weight zero is the constant given by its vertex value. -/
theorem eq_algebraMap_of_weight_zero [Algebra.FiniteType ℂ R] [IsReduced R]
    (h : HasReebDecomposition A δ) (o : R →ₐ[ℂ] ℂ)
    (huniq : ∀ ξ : R →ₐ[ℂ] ℂ, (∀ g a, ξ (A g a) = ξ a) → ξ = o)
    {a : R} (ha : ∀ t, A (δ t) a = a) : a = algebraMap ℂ R (o a) := by
  apply eq_of_complex_characters
  intro χ
  have ht := h.tendsto_character o huniq χ a
  simp only [ha] at ht
  rw [AlgHom.commutes]
  change χ a = o a
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- Every function of strictly positive weight vanishes at the vertex. -/
theorem vertex_eq_zero_of_pos (h : HasReebDecomposition A δ) (o : R →ₐ[ℂ] ℂ)
    (huniq : ∀ ξ : R →ₐ[ℂ] ℂ, (∀ g a, ξ (A g a) = ξ a) → ξ = o)
    {a : R} {b : ℝ} (hb : 0 < b)
    (ha : ∀ t, A (δ t) a = (Real.exp (b * t) : ℂ) • a) : o a = 0 :=
  tendsto_nhds_unique (h.tendsto_character o huniq o a) (tendsto_zero o hb ha)

end HasReebDecomposition
end LeanGeometry.Kahler
