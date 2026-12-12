module

public import LeanGeometry.GMT.QValued.DLSCubeEuclidean
import Mathlib.Tactic.Ring

/-! # Weighted local averages for the Euclidean cube extension -/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Metric
open scoped NNReal
attribute [local instance] matchingMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type*} [Fintype I] {Q : ℕ} {r s D R : ℝ}

@[expose] def dlsMean (w : I → ℝ) (f : I → E) : E := ∑ i, w i • f i

private theorem mean_sub (f : I → E) (a : E) {w : I → ℝ} (hw : ∑ i, w i = 1) :
    dlsMean w f - a = ∑ i, w i • (f i - a) := by
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hw,one_smul,dlsMean]

theorem dlsMean_near {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    {a : E} {f : I → E} (h : ∀ i, 0 < w i → dist (f i) a ≤ R) :
    dist (dlsMean w f) a ≤ R := by
  rw [dist_eq_norm,mean_sub _ _ hw']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * R := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul,Real.norm_of_nonneg (hw i),← dist_eq_norm]
      rcases (hw i).eq_or_lt with he|hp
      · rw [← he,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (h i hp) (hw i)
    _ = R := by rw [← Finset.sum_mul,hw',one_mul]

private theorem weighted_term {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hD : 0 ≤ D) (x y : E)
    (hx : 0 < u → ‖x‖ ≤ R) (hy : 0 < v → ‖y‖ ≤ R)
    (h : 0 < u → 0 < v → ‖x-y‖ ≤ D) :
    ‖u • x - v • y‖ ≤ u * D + |u-v| * R := by
  rcases hu.eq_or_lt with he|hu'
  · rw [← he,zero_smul,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,
      zero_mul,zero_add,zero_sub,abs_neg]
    rcases hv.eq_or_lt with he|hp
    · simp [← he]
    exact mul_le_mul_of_nonneg_left (hy hp) (abs_nonneg _)
  rcases hv.eq_or_lt with he|hv'
  · rw [← he,zero_smul,sub_zero,norm_smul,Real.norm_eq_abs,sub_zero]
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (hx hu') (abs_nonneg _))
  rw [show u • x - v • y = u • (x-y) + (u-v) • y by rw [smul_sub,sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hu,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left (h hu' hv') hu)
    (mul_le_mul_of_nonneg_left (hy hv') (abs_nonneg _))

theorem dlsMean_compare {w v : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (hv : ∀ i, 0 ≤ v i) (hv' : ∑ i, v i = 1)
    (hD : 0 ≤ D) {a : E} {f g : I → E}
    (hf : ∀ i, 0 < w i → dist (f i) a ≤ R)
    (hg : ∀ i, 0 < v i → dist (g i) a ≤ R)
    (h : ∀ i, 0 < w i → 0 < v i → dist (f i) (g i) ≤ D) :
    dist (dlsMean w f) (dlsMean v g) ≤ D + (∑ i, |w i-v i|) * R := by
  rw [dist_eq_norm,← sub_sub_sub_cancel_right _ _ a,mean_sub _ _ hw',mean_sub _ _ hv',
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, (w i * D + |w i - v i| * R) := by
      refine Finset.sum_le_sum fun i _ => weighted_term (hw i) (hv i) hD _ _
        (fun hi => (dist_eq_norm (f i) a) ▸ hf i hi) (fun hi => (dist_eq_norm (g i) a) ▸ hg i hi) ?_
      intro hi hi'
      rw [sub_sub_sub_cancel_right,← dist_eq_norm]
      exact h i hi hi'
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,hw',one_mul]

omit [NormedSpace ℝ E] in
theorem dls_match_sheets (A B : Sym E Q) :
    ∃ p : Equiv.Perm (Fin Q), ∀ i, dist (sheets A i) (sheets B (p i)) ≤ dist A B := by
  obtain ⟨p,hp⟩ := matchingDist_attained A B
  have he : dist A B = pairingCost (sheets A) (sheets B ∘ p) :=
    hp.trans (pairingCost_eq _ _).symm
  refine ⟨p,fun i => ?_⟩
  rw [he]
  exact PiLp.dist_apply_le (WithLp.toLp 2 (sheets A)) (WithLp.toLp 2 (sheets B ∘ p)) i

omit [NormedSpace ℝ E] in
theorem dls_match_of_labels {a b : Fin Q → E} (hD : 0 ≤ D)
    (h : ∀ i, dist (a i) (b i) ≤ D) :
    dist (forgetLabels (WithLp.toLp 2 a)) (forgetLabels (WithLp.toLp 2 b)) ≤ (Q:ℝ) * D := by
  have he := forgetLabels_lipschitz.dist_le_mul (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  rw [NNReal.coe_one,one_mul] at he
  refine he.trans ?_
  change pairingCost a b ≤ _
  rw [pairingCost_eq,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  refine (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => pow_le_pow_left₀ dist_nonneg (h i) 2)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow]
  have hQ : (Q:ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast (show Q ≤ Q^2 by nlinarith)
  exact mul_le_mul_of_nonneg_right hQ (sq_nonneg D)

end LeanGeometry.QValued
