module

public import LeanGeometry.Geometry.Kahler.GlobalPotential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Parabolic Hölder bounds for a smooth cutoff in another chart

Only points at which the cutoff is nonzero require control of the transition
map. Their closure inside the test compactum stays in the overlap. The bound
therefore applies to all time pairs with one constant for the whole family
of local approximations.
-/

public section
namespace KAWA

open Set
open scoped ContDiff Manifold NNReal

private theorem cutoff_product_le {p q u v B C D : ℝ} (hp : ‖p‖ ≤ B)
    (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ C) (hD : 0 ≤ D)
    (hd : p ≠ 0 → q ≠ 0 → ‖u - v‖ ≤ D) :
    ‖p * u - q * v‖ ≤ ‖p - q‖ * C + B * D := by
  have h := mul_nonneg ((norm_nonneg _).trans hp) hD
  by_cases hp' : p = 0
  · rw [hp', zero_mul, zero_sub, norm_neg, norm_mul, zero_sub, norm_neg]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) h
  by_cases hq' : q = 0
  · rw [hq', zero_mul, sub_zero, norm_mul, sub_zero]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) h
  rw [show p * u - q * v = (p - q) * v + p * (u - v) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    (mul_le_mul hp (hd hp' hq') (norm_nonneg _) ((norm_nonneg _).trans hp))

private theorem cutoff_increment_le {α p q d A B s : ℝ} (hα : 0 < α) (hl : α ≤ 1)
    (hd : 0 ≤ d) (hs : 0 ≤ s) (hA : 0 ≤ A)
    (hp : ‖p‖ ≤ B) (hq : ‖q‖ ≤ B) (h : ‖p - q‖ ≤ A * d) :
    ‖p - q‖ ≤ (A + (B + B)) * (d ^ 2 + s) ^ (α / 2) := by
  have hb := (norm_nonneg _).trans hp
  have hpow := Real.rpow_le_rpow (sq_nonneg d) (le_add_of_nonneg_right hs) (half_pos hα).le
  rw [← Real.rpow_natCast_mul hd, show ((2 : ℕ) : ℝ) * (α / 2) = α by norm_num; ring] at hpow
  rcases le_total d 1 with hsmall | hlarge
  · have hh := Real.rpow_le_rpow_of_exponent_ge' hd hsmall hα.le hl
    rw [Real.rpow_one] at hh
    exact h.trans (mul_le_mul (le_add_of_nonneg_right (add_nonneg hb hb))
      (hh.trans hpow) hd (add_nonneg hA (add_nonneg hb hb)))
  · have hh := (Real.one_le_rpow hlarge hα.le).trans hpow
    exact ((norm_sub_le _ _).trans (add_le_add hp hq)).trans
      ((le_add_of_nonneg_left hA).trans (le_mul_of_one_le_right
        (add_nonneg hA (add_nonneg hb hb)) hh))

private theorem chart_weight_le {α d e A s : ℝ} (hα : 0 < α) (hs : 0 ≤ s)
    (he : 0 ≤ e) (h : e ≤ A * d) :
    (e ^ 2 + s) ^ (α / 2) ≤ (A ^ 2 + 1) ^ (α / 2) * (d ^ 2 + s) ^ (α / 2) := by
  rw [← Real.mul_rpow (add_nonneg (sq_nonneg _) zero_le_one) (add_nonneg (sq_nonneg _) hs)]
  apply Real.rpow_le_rpow (add_nonneg (sq_nonneg _) hs) _ (half_pos hα).le
  refine (add_le_add_left (pow_le_pow_left₀ he h 2) s).trans ?_
  rw [mul_pow, add_mul, mul_add, one_mul]
  linarith only [mul_nonneg (sq_nonneg A) hs, sq_nonneg d]

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => Fin n → ℂ

/-- One constant controls all cutoff local functions in the test chart,
including pairs for which one or both cutoff values vanish. -/
theorem exists_chartPatch_bound {α C : ℝ} (hα : 0 < α) (hl : α ≤ 1) (hC : 0 ≤ C)
    (a b : Chart n X) {K : Set V} (hk : IsCompact K) (hb : K ⊆ b.val.target)
    (ρ : X → ℝ) (hs : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ ρ) (ht : tsupport ρ ⊆ a.val.source) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u : V × ℝ → ℝ, (∀ p, ‖u p‖ ≤ C) →
      (∀ p q, ‖u p - u q‖ ≤ C * (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ (α / 2)) →
      ∀ z ∈ K, ∀ y ∈ K, ∀ t r : ℝ,
        ‖ρ (b.val.symm z) * u (a.val (b.val.symm z),t) -
          ρ (b.val.symm y) * u (a.val (b.val.symm y),r)‖ ≤
            L * (dist z y ^ 2 + |t - r|) ^ (α / 2) := by
  have hρ : LocallyLipschitzOn K (ρ ∘ b.val.symm) := by
    intro z hz
    obtain ⟨A, s, hs', hA⟩ :=
      ((smooth_in_chart ⟨ρ, hs⟩ b (hb hz)).of_le (m := 1) (by simp)).exists_lipschitzOnWith
    exact ⟨A, s, mem_nhdsWithin_of_mem_nhds hs', hA⟩
  obtain ⟨A, hA⟩ := hρ.exists_lipschitzOnWith_of_compact hk
  obtain ⟨B₀, hB₀⟩ := hk.exists_bound_of_continuousOn hA.continuousOn
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hbound (z : V) (hz : z ∈ K) : ‖ρ (b.val.symm z)‖ ≤ B :=
    le_max_of_le_left (hB₀ z hz)
  let S := K ∩ b.val.symm ⁻¹' tsupport ρ
  have hS : IsCompact S := hk.of_isClosed_subset
    ((b.val.continuousOn_symm.mono hb).preimage_isClosed_of_isClosed
      hk.isClosed (isClosed_tsupport ρ)) inter_subset_left
  have htr : LocallyLipschitzOn S (a.val ∘ b.val.symm) := by
    intro z hz
    obtain ⟨M, s, hs', hM⟩ :=
      ((chart_change_contDiffAt b a (hb hz.1) (ht hz.2)).of_le
        (m := 1) (by simp)).exists_lipschitzOnWith
    exact ⟨M, s, mem_nhdsWithin_of_mem_nhds hs', hM⟩
  obtain ⟨M, hM⟩ := htr.exists_lipschitzOnWith_of_compact hS
  let R := ((M : ℝ) ^ 2 + 1) ^ (α / 2)
  have hR : 0 ≤ R := Real.rpow_nonneg (add_nonneg (sq_nonneg _) zero_le_one) _
  refine ⟨(A + (B + B)) * C + B * (C * R), by positivity, ?_⟩
  intro u hu hd z hz y hy t r
  let W := (dist z y ^ 2 + |t - r|) ^ (α / 2)
  have hW : 0 ≤ W := Real.rpow_nonneg (add_nonneg (sq_nonneg _) (abs_nonneg _)) _
  have hdiff : ‖ρ (b.val.symm z) - ρ (b.val.symm y)‖ ≤ (A + (B + B)) * W := by
    apply cutoff_increment_le hα hl dist_nonneg (abs_nonneg _) A.property
      (hbound z hz) (hbound y hy)
    rw [← dist_eq_norm]
    exact hA.dist_le_mul z hz y hy
  refine (cutoff_product_le (hbound z hz) (hu _) (hu _)
    (mul_nonneg (mul_nonneg hC hR) hW) ?_).trans ?_
  · intro hp hq
    have hdist := hM.dist_le_mul z ⟨hz, subset_tsupport ρ hp⟩ y ⟨hy, subset_tsupport ρ hq⟩
    refine (hd _ _).trans ?_
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_left (chart_weight_le hα (abs_nonneg _) dist_nonneg hdist) hC
  · refine (add_le_add_left (mul_le_mul_of_nonneg_right hdiff hC) _).trans_eq ?_
    dsimp only [W]
    ring

end KAWA
