module

public import LeanGeometry.GMT.QValued.HirschRetraction
import LeanGeometry.GMT.QValued.DLSLineExtension
import Mathlib.Tactic.Linarith

/-! # Constant speed segments in the matching metric

Metric ingredients for the interval cases of De Lellis–Spadaro,
*Q-valued functions revisited*, arXiv:0803.0060v4, Theorem 0.8 and
Proposition 3.5. The segment maximum principle uses corrected Lemma 3.7.
None of the metric arguments here requires a choice of Sobolev representative.
-/

public section
noncomputable section
namespace LeanGeometry.QValued

variable {E : Type*} [NormedAddCommGroup E] {Q : ℕ}

/-- The entire metric segment between two points of a sufficiently small
closed ball stays in the ball. Retraction would shorten the broken line
through any outside point, contradicting equality in the triangle inequality. -/
theorem dls_segment_maximum [InnerProductSpace ℝ E] {T A B C : Sym E Q} {r : ℝ}
    (hr : 0 ≤ r) (hsep : ENNReal.ofReal (4*r) < dlsSeparation T)
    (hA : matchingDist A T ≤ r) (hC : matchingDist C T ≤ r)
    (hseg : matchingDist A B + matchingDist B C = matchingDist A C) :
    matchingDist B T ≤ r := by
  by_contra! hout
  obtain ⟨θ, _, hfix, hshort, hstrict⟩ :=
    dls_lemma_3_7_corrected hr T ((ofReal_lt_dlsSeparation_iff T).mp hsep)
  have hne : B ≠ A := by
    rintro rfl
    exact hout.not_ge hA
  have hleft := hstrict B A hne hout
  have hright := hshort B C
  rw [hfix A hA, matchingDist_comm (θ B), matchingDist_comm B] at hleft
  rw [hfix C hC] at hright
  exact (matchingDist_triangle A (θ B) C).not_gt ((add_lt_add_of_lt_of_le hleft hright).trans_eq hseg)

/-- Any curve attaining the smallest possible Lipschitz bound between its
endpoints is a constant speed geodesic. This includes constant endpoints. -/
theorem dls_interval_distance_eq {a b : ℝ} (hab : a < b) {f : ℝ → Sym E Q}
    (hf : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      matchingDist (f x) (f y) ≤ matchingDist (f a) (f b) / (b-a) * |x-y|) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      matchingDist (f x) (f y) = matchingDist (f a) (f b) / (b-a) * |x-y| := by
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [matchingDist_comm, abs_sub_comm]
    exact this y hy x hx (le_of_not_ge hxy)
  apply le_antisymm (hf x hx y hy)
  have hl := hf a (Set.left_mem_Icc.mpr hab.le) x hx
  have hr := hf y hy b (Set.right_mem_Icc.mpr hab.le)
  rw [abs_of_nonpos (sub_nonpos.mpr hx.1)] at hl
  rw [abs_of_nonpos (sub_nonpos.mpr hy.2)] at hr
  rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
  have hlen := div_mul_cancel₀ (matchingDist (f a) (f b)) (sub_pos.mpr hab).ne'
  linarith only [hlen, hl, hr, matchingDist_triangle (f a) (f x) (f b),
    matchingDist_triangle (f x) (f y) (f b)]

/-- Interpolating optimally matched sheets gives the sharp endpoint bound. -/
theorem dls_interval_interpolation [NormedSpace ℝ E] {a b : ℝ} (hab : a < b)
    (A C : Sym E Q) :
    ∃ f : ℝ → Sym E Q, f a = A ∧ f b = C ∧ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      matchingDist (f x) (f y) ≤ matchingDist A C / (b-a) * |x-y| := by
  let _ := matchingMetric Q E
  let K : NNReal := ⟨matchingDist A C / (b-a),
    div_nonneg (show 0 ≤ dist A C from dist_nonneg) (sub_pos.mpr hab).le⟩
  have hbound : dist A C ≤ K * dist a b := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hab)]
    exact (div_mul_cancel₀ (matchingDist A C) (sub_pos.mpr hab).ne').ge
  obtain ⟨f,hf,ha,hb⟩ := matching_interpolate_pair hbound
  refine ⟨f,ha,hb,fun x _ y _ => ?_⟩
  have h := hf.dist_le_mul x y
  rw [Real.dist_eq] at h
  exact h

/-- Constant-speed parametrization of a segment in the matching metric. -/
theorem dls_interval_geodesic [NormedSpace ℝ E] {a b : ℝ} (hab : a < b)
    (A C : Sym E Q) :
    ∃ f : ℝ → Sym E Q, f a = A ∧ f b = C ∧ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      matchingDist (f x) (f y) = matchingDist A C / (b-a) * |x-y| := by
  obtain ⟨f,ha,hb,hf⟩ := dls_interval_interpolation hab A C
  subst A
  subst C
  exact ⟨f,rfl,rfl,dls_interval_distance_eq hab hf⟩

end LeanGeometry.QValued
