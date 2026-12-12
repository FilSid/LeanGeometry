module

public import LeanGeometry.GMT.QValued.DLSIntervalMinimizer
public import LeanGeometry.GMT.QValued.DLSBallSplitting
import LeanGeometry.GMT.QValued.DLSProductGeodesic
import Mathlib.Tactic.Linarith

/-! # Maximum principle and decomposition of interval minimizers

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Propositions 3.5–3.6 (pp. 36–37) for the real interval. In dimension one
the boundary trace consists of two values. The metric characterization of
minimizers permits a direct proof, including when the two traces agree.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set
attribute [local instance] matchingMetric
variable {E : Type*} [NormedAddCommGroup E] {Q : ℕ} {a b : ℝ} {f : ℝ → Sym E Q}

/-- Theorem 0.9 on intervals, with exponent one and optimal Lipschitz constant. -/
theorem IsIntervalDirMinimizing.lipschitzOn [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hab : a < b) (hf : IsIntervalDirMinimizing a b f) :
    LipschitzOnWith (matchingDist (f a) (f b) / (b-a)).toNNReal f (Icc a b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hK := div_nonneg (show 0 ≤ matchingDist (f a) (f b) from
    (show 0 ≤ dist (f a) (f b) from dist_nonneg)) (sub_pos.mpr hab).le
  rw [Real.coe_toNNReal _ hK, Real.dist_eq]
  exact ((dls_interval_minimizing_iff hab f).mp hf x hx y hy).le

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Proposition 3.5 in dimension one, with the original separation ratio
and closed ball, also for a single support point (infinite separation). -/
theorem dls_interval_maximum (hab : a < b) (hf : IsIntervalDirMinimizing a b f)
    {T : Sym E Q} {r : ℝ} (hr : 0 ≤ r) (hsep : ENNReal.ofReal (4*r) < dlsSeparation T)
    (ha : matchingDist (f a) T ≤ r) (hb : matchingDist (f b) T ≤ r) :
    ∀ x ∈ Icc a b, matchingDist (f x) T ≤ r := by
  intro x hx
  apply dls_segment_maximum hr hsep ha hb
  have he := (dls_interval_minimizing_iff hab f).mp hf
  rw [he a (left_mem_Icc.mpr hab.le) x hx, he x hx b (right_mem_Icc.mpr hab.le),
    abs_of_nonpos (sub_nonpos.mpr hx.1), abs_of_nonpos (sub_nonpos.mpr hx.2), ← mul_add,
    show -(a-x) + -(x-b) = b-a by linarith, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']

/-- Proposition 3.6 on an interval. The same α(Q) works for every target
dimension. Positive multiplicities require Q ≥ 2. No assumption on the
number of distinct support points of the center is made. -/
theorem dls_interval_decomposition (hab : a < b) (hQ : 1 < Q)
    (hf : IsIntervalDirMinimizing a b f) (T : Sym E Q)
    (ha : matchingDist (f a) T ≤ dlsDecompositionConstant Q * Metric.diam {x | x ∈ T})
    (hb : matchingDist (f b) T ≤ dlsDecompositionConstant Q * Metric.diam {x | x ∈ T}) :
    ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ K + L = Q ∧
      ∃ (g : ℝ → Sym E K) (h : ℝ → Sym E L),
        IsIntervalDirMinimizing a b g ∧ IsIntervalDirMinimizing a b h ∧
        ∀ x ∈ Icc a b, (g x).val + (h x).val = (f x).val := by
  by_cases ht : dlsSeparation T < ⊤
  · obtain ⟨S,r,hr,hsep,hball⟩ := dls_decomposition_radius T ht
    have hsep' := (ofReal_lt_dlsSeparation_iff S).mpr
      (fun _ hu _ hv hne => hsep.trans_le (hirschSeparation_le_dist hu hv hne))
    have hbound := dls_interval_maximum hab hf hr.le hsep' (hball _ ha) (hball _ hb)
    let F (x : ℝ) := if x ∈ Icc a b then f x else S
    have hF : ∀ x, matchingDist (F x) S ≤ r := by
      intro x
      unfold F
      split_ifs with hx
      · exact hbound x hx
      · simpa only [matchingDist_self] using hr.le
    obtain ⟨K,L,hK,hL,hcard,g,h,hval,_,hsq⟩ := dls_small_ball_splitting S hr.le hsep F hF
    have heq : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, matchingDist (f x) (f y) ^ 2 =
        matchingDist (g x) (g y) ^ 2 + matchingDist (h x) (h y) ^ 2 := by
      intro x hx y hy
      simpa only [F, ite_eq_left hx, ite_eq_left hy] using hsq x y
    have hgeo := (dls_interval_minimizing_iff hab f).mp hf
    refine ⟨K,L,hK,hL,hcard,g,h,(dls_interval_minimizing_iff hab g).mpr
      (dls_geodesic_factor hab f g h hgeo heq), (dls_interval_minimizing_iff hab h).mpr
      (dls_geodesic_factor hab f h g hgeo ?_), ?_⟩
    · exact fun x hx y hy => (heq x hx y hy).trans (add_comm _ _)
    · intro x hx
      simpa only [F, ite_eq_left hx] using hval x
  · have hs : Set.Subsingleton {x | x ∈ T} :=
      fun _ hu _ hv => by_contra fun hne => ht ((dlsSeparation_lt_top_iff T).mpr
        ⟨_,hu,_,hv,hne⟩)
    rw [Metric.diam_subsingleton hs, mul_zero] at ha hb
    have hsep : ENNReal.ofReal (4 * 0) < dlsSeparation T := by
      rw [top_unique (le_of_not_gt ht)]
      exact ENNReal.ofReal_lt_top
    have hbound := dls_interval_maximum hab hf le_rfl hsep ha hb
    obtain ⟨u,hu⟩ := Multiset.card_pos_iff_exists_mem.mp
      (show 0 < T.val.card by rw [T.property]; omega)
    have ht' : T = Sym.replicate Q u := Sym.eq_replicate_iff.mpr (fun _ hv => hs hv hu)
    have hconst (n : ℕ) : IsIntervalDirMinimizing a b (fun _ => Sym.replicate n u) :=
      (dls_interval_minimizing_iff hab _).mpr (by simp [matchingDist_self])
    refine ⟨1,Q-1,by decide,by omega,by omega,_,_,hconst 1,hconst (Q-1),?_⟩
    intro x hx
    have he : f x = T := dist_le_zero.mp (hbound x hx)
    rw [he,ht',Sym.val_replicate,Sym.val_replicate,Sym.val_replicate,
      ← Multiset.replicate_add,show 1+(Q-1) = Q by omega]

/-- If the decomposition assertion is read as including Q = 1, even constant
data meet the boundary bound for every α and cannot split into two positive
multiplicities. This is a qualification on the range of Q. -/
theorem dls_interval_decomposition_one_obstruction (α : ℝ) :
    ∃ (f : ℝ → Sym ℝ 1) (T : Sym ℝ 1), IsIntervalDirMinimizing 0 1 f ∧
      (∀ x : ℝ, matchingDist (f x) T ≤ α * Metric.diam {u | u ∈ T}) ∧
      ¬ ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ K + L = 1 := by
  let T := Sym.replicate 1 (0 : ℝ)
  have hsub : Set.Subsingleton {u | u ∈ T} := by
    intro u hu v hv
    exact (Sym.mem_replicate.mp hu).2.trans (Sym.mem_replicate.mp hv).2.symm
  refine ⟨fun _ => T,T,(dls_interval_minimizing_iff (by norm_num) _).mpr ?_,?_,?_⟩
  · simp [matchingDist_self]
  · simp [matchingDist_self,Metric.diam_subsingleton hsub]
  · omega

end LeanGeometry.QValued
