module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Normed.Module.Annihilator

/-!
# Dense range from a coercive formal adjoint

The two section spaces need not be complete. Approximate each continuous
functional annihilating the range by inner products, with simultaneous
control of the error after applying the operator. Coercivity forces the
approximating vectors to tend to zero. A finite partition of the identity
allows the approximations to be constructed locally.
-/

public section
namespace LeanGeometry.DiracCompletion

open scoped InnerProductSpace

variable {S T : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T]
  (D : S →ₗ[ℂ] T) (E : T →ₗ[ℂ] S)

/-- A coercive formal adjoint and simultaneous approximation of annihilating
functionals in the two test norms imply dense range. -/
theorem denseRange_of_adjoint_approx
    (hadj : ∀ t s, ⟪t, D s⟫_ℂ = ⟪E t, s⟫_ℂ)
    (hcoer : ∃ C : ℝ, ∀ t, ‖t‖ ≤ C * ‖E t‖)
    (happrox : ∀ ℓ : T →L[ℂ] ℂ, (∀ s, ℓ (D s) = 0) → ∀ ε : ℝ, 0 < ε →
      ∃ t : T, (∀ v, ‖ℓ v - ⟪t, v⟫_ℂ‖ ≤ ε * ‖v‖) ∧
        (∀ s, ‖⟪t, D s⟫_ℂ‖ ≤ ε * ‖s‖)) :
    DenseRange D := by
  obtain ⟨C, hC⟩ := hcoer
  intro v
  change v ∈ D.range.topologicalClosure
  apply (D.range.mem_topologicalClosure_iff_forall_dual_eq_zero v).mpr
  intro ℓ hℓ
  by_contra hv
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_mul_lt (norm_pos_iff.mpr hv) ((1 + |C|) * ‖v‖)
  obtain ⟨t, ht, htD⟩ := happrox ℓ (fun s ↦ hℓ _ ⟨s, rfl⟩) ε hε
  have hEt : ‖E t‖ ≤ ε := by
    rw [← innerSL_apply_norm ℂ]
    apply ContinuousLinearMap.opNorm_le_bound _ hε.le
    intro s
    rw [innerSL_apply_apply, ← hadj]
    exact htD s
  have ht' : ‖t‖ ≤ |C| * ε :=
    (hC t).trans (mul_le_mul (le_abs_self _) hEt (norm_nonneg _) (abs_nonneg _))
  apply hsmall.not_ge
  calc
    ‖ℓ v‖ ≤ ‖ℓ v - ⟪t, v⟫_ℂ‖ + ‖⟪t, v⟫_ℂ‖ := norm_le_norm_sub_add _ _
    _ ≤ ε * ‖v‖ + |C| * ε * ‖v‖ := add_le_add (ht v)
      ((norm_inner_le_norm t v).trans (mul_le_mul_of_nonneg_right ht' (norm_nonneg _)))
    _ = (1 + |C|) * ‖v‖ * ε := by ring

/-- Cutoff approximations can be summed. The differentiated test on each patch
retains the term `ℓ (A i (D s))`, which cancels only in the sum over patches. -/
theorem denseRange_of_local_adjoint_approx {ι : Type*} [Fintype ι]
    (hadj : ∀ t s, ⟪t, D s⟫_ℂ = ⟪E t, s⟫_ℂ)
    (hcoer : ∃ C : ℝ, ∀ t, ‖t‖ ≤ C * ‖E t‖)
    (A : ι → T →ₗ[ℂ] T) (hsum : ∀ v, ∑ i, A i v = v)
    (happrox : ∀ ℓ : T →L[ℂ] ℂ, (∀ s, ℓ (D s) = 0) → ∀ i, ∀ ε : ℝ, 0 < ε →
      ∃ t : T, (∀ v, ‖ℓ (A i v) - ⟪t, v⟫_ℂ‖ ≤ ε * ‖v‖) ∧
        (∀ s, ‖ℓ (A i (D s)) - ⟪t, D s⟫_ℂ‖ ≤ ε * ‖s‖)) :
    DenseRange D := by
  apply denseRange_of_adjoint_approx D E hadj hcoer
  intro ℓ hℓ ε hε
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt hε (Fintype.card ι : ℝ)
  choose t ht htD using fun i ↦ happrox ℓ hℓ i δ hδ
  have hbound (v : T) (r : ℝ) (hr : 0 ≤ r)
      (h : ∀ i, ‖ℓ (A i v) - ⟪t i, v⟫_ℂ‖ ≤ δ * r) :
      ‖ℓ v - ⟪∑ i, t i, v⟫_ℂ‖ ≤ ε * r := by
    calc
      ‖ℓ v - ⟪∑ i, t i, v⟫_ℂ‖ = ‖∑ i, (ℓ (A i v) - ⟪t i, v⟫_ℂ)‖ := by
        rw [Finset.sum_sub_distrib, ← map_sum, hsum, sum_inner]
      _ ≤ ∑ i, ‖ℓ (A i v) - ⟪t i, v⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, δ * r := Finset.sum_le_sum fun i _ ↦ h i
      _ = Fintype.card ι * δ * r := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      _ ≤ ε * r := mul_le_mul_of_nonneg_right hsmall.le hr
  refine ⟨∑ i, t i, fun v ↦ hbound v ‖v‖ (norm_nonneg v) (fun i ↦ ht i v), ?_⟩
  intro s
  simpa only [hℓ s, zero_sub, norm_neg] using
    hbound (D s) ‖s‖ (norm_nonneg s) (fun i ↦ htD i s)

end LeanGeometry.DiracCompletion
