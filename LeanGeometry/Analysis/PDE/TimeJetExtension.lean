module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Extension of an infinite sequence of time derivatives with smooth parameters

For the initial face in Tosatti, KAWA §3.3, p. 15, prescribe the derivatives at time zero
of a globally smooth function near a compact subset of a spatial chart.
Each Taylor monomial is cut off in space-time and then rescaled only
in time. The scale for degree `n` controls every derivative of order less
than `n` by `2⁻ⁿ`, leaving its time derivatives at zero unchanged.
-/

public section
namespace LeanGeometry

open Filter Set
open scoped ContDiff Topology Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem jet_cutoff_term [FiniteDimensional ℝ E] {U K : Set E}
    (ho : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (n : ℕ) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a U) :
    ∃ b : E × ℝ → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      ∀ x ∈ K, (fun t ↦ b (x, t)) =ᶠ[𝓝 0] fun t ↦ a x / (n.factorial : ℝ) * t ^ n := by
  have hL := hk.prod (isCompact_singleton (x := (0 : ℝ)))
  obtain ⟨W, hW, hLW, hWU, hc⟩ :=
    exists_open_between_and_isCompact_closure hL (ho.prod (isOpen_univ (X := ℝ)))
      (fun _ hp ↦ ⟨hku hp.1, mem_univ _⟩)
  obtain ⟨χ, hχ, hz, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, E × ℝ) hL.isClosed
      (t := W) (by rwa [hW.interior_eq])
  have hsm : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp χ.contMDiff
  refine ⟨fun p ↦ χ p * (a p.1 / (n.factorial : ℝ) * p.2 ^ n), ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ closure W
    · have h := (ha.contDiffAt (ho.mem_nhds (hWU hp).1)).comp p contDiffAt_fst
      exact hsm.contDiffAt.mul ((h.div_const _).mul (contDiffAt_snd.pow _))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hp] with q hq
      rw [hz q (fun h ↦ hq (subset_closure h)), zero_mul]
  · apply HasCompactSupport.of_support_subset_isCompact hc
    intro p hp
    by_contra h
    exact hp (by simp only [hz p (fun h' ↦ h (subset_closure h')), zero_mul])
  · intro x hx
    have h : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝 0) (𝓝 (x, 0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hm : (x, (0 : ℝ)) ∈ K ×ˢ {(0 : ℝ)} := ⟨hx, rfl⟩
    filter_upwards [h.eventually (hχ.filter_mono (nhds_le_nhdsSet hm))] with t ht
    simp only [ht, one_mul]

private noncomputable def jetStretch (r : ℝ) : (E × ℝ) →L[ℝ] E × ℝ :=
  (ContinuousLinearMap.fst ℝ E ℝ).prod (r • ContinuousLinearMap.snd ℝ E ℝ)

private theorem jetStretch_norm_le {r : ℝ} (hr : 1 ≤ r) :
    ‖jetStretch (E := E) r‖ ≤ r := by
  have h := zero_le_one.trans hr
  apply ContinuousLinearMap.opNorm_le_bound _ h
  intro p
  change ‖(p.1, r * p.2)‖ ≤ r * ‖p‖
  rw [Prod.norm_def, Prod.norm_def, norm_mul, Real.norm_of_nonneg h]
  exact max_le ((le_max_left _ _).trans (le_mul_of_one_le_left
    ((norm_nonneg _).trans (le_max_left _ _)) hr))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) h)

private theorem jet_bound_stretch {b : E × ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (k n : ℕ) {r C : ℝ} (hr : 1 ≤ r)
    (hC : ∀ p, ‖iteratedFDeriv ℝ k b p‖ ≤ C) (p : E × ℝ) :
    ‖iteratedFDeriv ℝ k ((r ^ n)⁻¹ • (b ∘ jetStretch r)) p‖ ≤ C * r ^ k / r ^ n := by
  have h : 0 ≤ r := zero_le_one.trans hr
  have hcp : ContDiff ℝ ∞ (b ∘ jetStretch (E := E) r) :=
    hb.comp (jetStretch (E := E) r).contDiff
  rw [iteratedFDeriv_const_smul_apply (hcp.of_le (by simp)).contDiffAt,
    norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg h,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hb _ (by simp),
    div_eq_mul_inv, mul_comm (_ * r ^ k)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg h n))
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (hC _) (pow_le_pow_left₀ (norm_nonneg _) (jetStretch_norm_le hr) k)
    (by positivity) ((norm_nonneg _).trans (hC p))

private theorem jet_slice {g : E × ℝ → ℝ} (h : ContDiff ℝ ∞ g) (k : ℕ) (x : E) :
    iteratedDeriv k (fun t ↦ g (x, t)) 0 =
      iteratedFDeriv ℝ k g (x, 0) (fun _ ↦ (0, 1)) := by
  have hd : ContDiff ℝ ∞ (fun p ↦ g ((x, (0 : ℝ)) + p)) :=
    h.comp (contDiff_const.add contDiff_id)
  have he : (fun t ↦ g (x, t)) =
      (fun p ↦ g ((x, (0 : ℝ)) + p)) ∘ ContinuousLinearMap.inr ℝ E ℝ := by
    funext t
    change g (x, t) = g (x + 0, 0 + t)
    rw [add_zero, zero_add]
  rw [he, iteratedDeriv_eq_iteratedFDeriv,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hd _ (by simp),
    iteratedFDeriv_comp_add_left, map_zero, add_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rfl

private theorem jet_tsum {f : ℕ → E × ℝ → ℝ} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    {v : ℕ → ℕ → ℝ} (hv : ∀ k, Summable (v k))
    (hb : ∀ k n p, ‖iteratedFDeriv ℝ k (f n) p‖ ≤ v k n)
    (k : ℕ) (x : E) :
    iteratedDeriv k (fun t ↦ ∑' n, f n (x, t)) 0 =
      ∑' n, iteratedDeriv k (fun t ↦ f n (x, t)) 0 := by
  have hs := contDiff_tsum (N := ⊤) hf (fun i _ ↦ hv i) (fun i n p _ ↦ hb i n p)
  rw [jet_slice hs, iteratedFDeriv_tsum_apply (N := ⊤) hf (fun i _ ↦ hv i)
    (fun i n p _ ↦ hb i n p) (by simp)]
  simp_rw [jet_slice (hf _)]
  have hsum : Summable (fun n ↦ iteratedFDeriv ℝ k (f n) (x, 0)) :=
    (hv k).of_norm_bounded (fun n ↦ hb k n (x, 0))
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E × ℝ) ℝ
    (fun _ ↦ (0, 1))).map_tsum hsum

private theorem jet_monomial {b : E × ℝ → ℝ} (k n : ℕ) {r c : ℝ} (hr : 1 ≤ r) {x : E}
    (he : (fun t ↦ b (x, t)) =ᶠ[𝓝 0] fun t ↦ c / (n.factorial : ℝ) * t ^ n) :
    iteratedDeriv k (fun t ↦ ((r ^ n)⁻¹ • (b ∘ jetStretch r)) (x, t)) 0 =
      if k = n then c else 0 := by
  have h : Tendsto (fun t ↦ r * t) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hmul : Continuous (fun t : ℝ ↦ r * t) := continuous_const.mul continuous_id
    simpa only [mul_zero] using hmul.tendsto 0
  have hg : (fun t ↦ ((r ^ n)⁻¹ • (b ∘ jetStretch r)) (x, t)) =ᶠ[𝓝 0]
      fun t ↦ c / (n.factorial : ℝ) * t ^ n := by
    filter_upwards [h.eventually he] with t ht
    change (r ^ n)⁻¹ * b (x, r * t) = _
    rw [ht, mul_pow]
    have hr' := zero_lt_one.trans_le hr
    field_simp
  have hcd : ContDiffAt ℝ (k : ℕ∞ω) (fun t : ℝ ↦ t ^ n) 0 := contDiffAt_id.pow _
  rw [hg.iteratedDeriv_eq k, iteratedDeriv_const_mul _ hcd, iteratedDeriv_fun_pow_zero]
  split
  · exact div_mul_cancel₀ c (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  · rw [Nat.cast_zero, mul_zero]

/-- The degree-`n` rescaling permits one common scale for all orders below `n`.
The finitely many exceptions for any fixed order do not affect summability. -/
private theorem jet_summable_bounds (b : ℕ → E × ℝ → ℝ)
    (hb : ∀ n, ContDiff ℝ ∞ (b n)) (hc : ∀ n, HasCompactSupport (b n)) :
    ∃ (r : ℕ → ℝ) (v : ℕ → ℕ → ℝ), (∀ n, 1 ≤ r n) ∧ (∀ k, Summable (v k)) ∧
      ∀ k n p, ‖iteratedFDeriv ℝ k (((r n) ^ n)⁻¹ • (b n ∘ jetStretch (r n))) p‖ ≤ v k n := by
  choose C hC hbound using fun n k ↦ (hc n).exists_bound_iteratedFDeriv (hb n) k
  let δ (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hd (n : ℕ) : 0 < δ n := pow_pos (by norm_num) _
  let r (n : ℕ) := max 1 (C n n / δ n)
  have hr (n : ℕ) : 1 ≤ r n := le_max_left _ _
  let v (k n : ℕ) := if k < n then δ n else C n k * r n ^ k / r n ^ n
  refine ⟨r, v, hr, ?_, ?_⟩
  · intro k
    have h : Summable δ := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    apply h.congr_atTop
    filter_upwards [eventually_gt_atTop k] with n hn
    exact (ite_eq_left hn).symm
  · intro k n p
    dsimp only [v]
    split
    next h =>
      apply (jet_bound_stretch (hb n) k n (hr n) (hbound n n k h.le) p).trans
      have hp := zero_lt_one.trans_le (hr n)
      apply (div_le_iff₀ (pow_pos hp n)).mpr
      calc
        C n n * r n ^ k ≤ r n * δ n * r n ^ k := mul_le_mul_of_nonneg_right
          ((div_le_iff₀ (hd n)).mp (le_max_right _ _)) (pow_nonneg hp.le _)
        _ = δ n * r n ^ (k + 1) := by rw [pow_succ]; ac_rfl
        _ ≤ δ n * r n ^ n := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (hr n) h) (hd n).le
    next => exact jet_bound_stretch (hb n) k n (hr n) (hbound n k k le_rfl) p

/-- Borel extension in the time variable, with smooth spatial parameters.
Given arbitrary smooth functions on an open spatial set, one smooth function
on all space-time realizes them as its successive time derivatives at zero on
any chosen compact subset. No bound uniform in the order is required. -/
theorem exists_time_jet_extension [FiniteDimensional ℝ E] {U K : Set E}
    (ho : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (a : ℕ → E → ℝ) (ha : ∀ n, ContDiffOn ℝ ∞ (a n) U) :
    ∃ g : E × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ n x, x ∈ K → iteratedDeriv n (fun t ↦ g (x, t)) 0 = a n x := by
  choose b hb hc he using fun n ↦ jet_cutoff_term ho hk hku n (ha n)
  obtain ⟨r, v, hr, hv, hbound⟩ := jet_summable_bounds b hb hc
  let f (n : ℕ) := ((r n) ^ n)⁻¹ • (b n ∘ jetStretch (r n))
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) :=
    ((hb n).comp (jetStretch (E := E) (r n)).contDiff).const_smul (r n ^ n)⁻¹
  refine ⟨fun p ↦ ∑' n, f n p,
    contDiff_tsum (N := ⊤) hf (fun k _ ↦ hv k) (fun k n p _ ↦ hbound k n p), ?_⟩
  intro k x hx
  rw [jet_tsum hf hv hbound k x, tsum_eq_single k]
  · exact (jet_monomial k k (hr k) (he k x hx)).trans (ite_eq_left rfl)
  · intro n hn
    exact (jet_monomial k n (hr n) (he n x hx)).trans (ite_eq_right hn.symm)

end LeanGeometry
