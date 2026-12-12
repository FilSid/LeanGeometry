module

public import LeanGeometry.GMT.QValued.DLSMinCompactLower
public import LeanGeometry.GMT.QValued.DLSMinCompactShell

/-! # Upper estimate by averaging nested comparisons

Each application of the cutoff comparison increases the outer open set.
Adding the resulting inequalities telescopes the energy of the shells,
so no energy convergence on spheres or regularity of the boundary is needed.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace Bornology
open scoped Topology ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ}
local notation "X" => Source m
local notation "Z" => Sym (Source n) Q
variable {Ω U : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
    {u : ℕ → Source m → Sym (Source n) Q}
    {b c : Fin m → Source m → ℝ} {A : Set (Source m)}
local notation "μΩ" => volume.restrict (Ω : Set X)

variable {B : ℕ → Fin m → Source m → ℝ} {M : ℝ}

private theorem distance_error (h : DLSWeakConvergence Ω 2 u f)
    (he : ∀ x ∉ (U : Set X), g x = f x) (hA : MeasurableSet A)
    (hs : A ⊆ (Ω : Set X)) (hu : ∀ x ∈ A, x ∉ (U : Set X))
    {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    ∀ᶠ k in atTop, L * (∫ x in A, matchingDist (g x) (u k x)^2) < ε := by
  have ht := h.metric_sq_tendsto.const_mul L
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hL) hk
  have hi := ((h.1 k).memLp_distance h.2.1).integrable_sq
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set hi (.of_forall fun _ =>
    sq_nonneg _) (Eventually.of_forall fun _ h => hs h))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hA] with x hx
  rw [he x (hu x hx)]
  exact congrArg (· ^ 2) (dist_comm (f x) (u k x))

private theorem one_step [NeZero n] [NeZero Q]
    (h : DLSWeakConvergence Ω 2 u f) (hΩ : IsBounded (Ω : Set X))
    (hm : ∀ k, IsDirMinimizing Ω (u k))
    (hB : ∀ k, IsLeastSobolevBound Ω 2 (u k) (B k))
    (hM : ∀ k, dlsEnergyOn (B k) Ω ≤ M)
    (hf : IsLeastSobolevBound Ω 2 f b) (hg : IsLeastSobolevBound Ω 2 g c)
    (he : ∀ x ∉ (U : Set X), g x = f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ V : Opens X, U ≤ V → IsCompact (closure (V : Set X)) →
      closure (V : Set X) ⊆ (Ω : Set X) →
      ∃ W : Opens X, U ≤ W ∧ IsCompact (closure (W : Set X)) ∧
        closure (W : Set X) ⊆ (Ω : Set X) ∧
        ∀ᶠ k in atTop, dlsEnergyOn (B k) U - dlsEnergyOn c U - ε ≤
          C * (dlsEnergyOn (B k) W + dlsEnergyOn c W) -
          C * (dlsEnergyOn (B k) V + dlsEnergyOn c V) := by
  obtain ⟨C,hC,hstep⟩ := dls_minimizer_shell (n:=n) (Q:=Q) hΩ
  refine ⟨C,hC,?_⟩
  intro V hu hk hs
  obtain ⟨W,L,hL,hv,hk',hs',hh⟩ := hstep V hk hs
  refine ⟨W,hu.trans hv,hk',hs',?_⟩
  have hu' := SetLike.coe_subset_coe.mpr hu
  have hv' := SetLike.coe_subset_coe.mpr hv
  have hV := (subset_closure (s:=(V : Set X))).trans hs
  have hW := (subset_closure (s:=(W : Set X))).trans hs'
  have ha := V.isOpen.measurableSet.diff U.isOpen.measurableSet
  have he' := hg.energy_eqOn hΩ hf ha (sdiff_subset.trans hV) (fun x hx => he x hx.2)
  filter_upwards [h.energy_lower hΩ hB hM hf ha (sdiff_subset.trans hV) (half_pos hε),
    distance_error h he (W.isOpen.measurableSet.diff V.isOpen.measurableSet)
      (sdiff_subset.trans hW) (fun _ hx hu'' => hx.2 (hu' hu'')) hL (half_pos hε)]
    with k hlo herr
  have hup := hh (hm k) (hB k) hg
  rw [← he',hg.1.energy_sdiff U.isOpen.measurableSet hu' hV,
    (hB k).1.energy_sdiff U.isOpen.measurableSet hu' hV] at hlo
  rw [(hB k).1.energy_sdiff V.isOpen.measurableSet hv' hW,
    hg.1.energy_sdiff V.isOpen.measurableSet hv' hW] at hup
  linarith only [hlo,hup,herr]

/-- The upper energy estimate against every global comparison map which
agrees with the weak limit outside the interior set. -/
theorem DLSWeakConvergence.energy_upper [NeZero n] [NeZero Q]
    (h : DLSWeakConvergence Ω 2 u f) (hΩ : IsBounded (Ω : Set X))
    (hm : ∀ k, IsDirMinimizing Ω (u k))
    (hB : ∀ k, IsLeastSobolevBound Ω 2 (u k) (B k))
    (hM : ∀ k, dlsEnergyOn (B k) Ω ≤ M)
    (hk : IsCompact (closure (U : Set X))) (hs : closure (U : Set X) ⊆ (Ω : Set X))
    (hg : IsLeastSobolevBound Ω 2 g c) (he : ∀ x ∉ (U : Set X), g x = f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, dlsEnergyOn (B k) U < dlsEnergyOn c U + ε := by
  obtain ⟨b,hb⟩ := h.2.1.exists_least_bound Ω.isOpen hΩ
  obtain ⟨C,hC,hstep⟩ := one_step h hΩ hm hB hM hb hg he (half_pos hε)
  have iter (N : ℕ) : ∃ V : Opens X, U ≤ V ∧ IsCompact (closure (V : Set X)) ∧
      closure (V : Set X) ⊆ (Ω : Set X) ∧
      ∀ᶠ k in atTop, (N:ℝ) * (dlsEnergyOn (B k) U - dlsEnergyOn c U - ε/2) ≤
        C * (dlsEnergyOn (B k) V + dlsEnergyOn c V) := by
    induction N with
    | zero =>
      refine ⟨U,le_rfl,hk,hs,.of_forall fun k => ?_⟩
      rw [Nat.cast_zero,zero_mul]
      exact mul_nonneg hC.le (add_nonneg (dlsEnergyOn_nonneg _ _) (dlsEnergyOn_nonneg _ _))
    | succ N ih =>
      obtain ⟨V,hu,hv,hs',hi⟩ := ih
      obtain ⟨W,hu',hw,hs'',hh⟩ := hstep V hu hv hs'
      refine ⟨W,hu',hw,hs'',?_⟩
      filter_upwards [hi,hh] with k hk' hh'
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [hk',hh']
  obtain ⟨N,hN⟩ := exists_nat_gt (C * (M + dlsEnergyOn c Ω) / (ε/2))
  have hn := (div_lt_iff₀ (half_pos hε)).mp hN
  obtain ⟨V,_,_,hV,hv⟩ := iter N
  have hs' := (subset_closure (s:=(V : Set X))).trans hV
  filter_upwards [hv] with k hk'
  have hup := hk'.trans_lt ((mul_le_mul_of_nonneg_left (add_le_add
    (((hB k).1.energy_mono hs').trans (hM k)) (hg.1.energy_mono hs')) hC.le).trans_lt hn)
  linarith only [lt_of_mul_lt_mul_left hup (Nat.cast_nonneg N)]

end LeanGeometry.QValued
