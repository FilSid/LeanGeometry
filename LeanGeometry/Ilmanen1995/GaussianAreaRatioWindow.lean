module

public import LeanGeometry.Ilmanen1995.GaussianClosedBallGrowth
import LeanGeometry.Ilmanen1995.IntegerDensityNeighborhoods
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform interval of almost constant mass ratios on a Gaussian limit

The number of geometric scales depends on the density bound and tolerance.
The chosen interval controls both open and closed balls at every radius,
without a sphere-null hypothesis.
-/

namespace LeanGeometry.Ilmanen1995
open Filter MeasureTheory Metric Set Topology

private theorem exists_small_ratio_drop {N : ℕ} {B σ : ℝ} (hN : B < N * (σ / 2))
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hf₀ : f 0 ≤ B) :
    ∃ n ≤ N, f n < f (n + 1) + σ / 2 := by
  by_contra! hh
  have h (i : ℕ) (hi : i ≤ N) : f i + i * (σ / 2) ≤ B := by
    induction i with
    | zero => simpa
    | succ i ih =>
      have h' := Nat.le_of_succ_le hi
      rw [Nat.cast_succ]
      linarith only [ih h', hh i h']
  linarith only [h N le_rfl, hf N, hN]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
private theorem upper_closedBall_of_open_ratio {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {p : E} {r u b : ℝ} (hru : r < u)
    (h : ∀ t ∈ Ioo r u, μ.real (ball p t) ≤ Real.pi * b * t ^ 2) :
    μ.real (closedBall p r) ≤ Real.pi * b * r ^ 2 := by
  have hc : Continuous (fun t : ℝ ↦ Real.pi * b * t ^ 2) := by fun_prop
  refine ge_of_tendsto (hc.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] r ≤ 𝓝 r)) ?_
  filter_upwards [Ioo_mem_nhdsGT hru] with t ht
  exact (measureReal_mono (closedBall_subset_ball ht.1) measure_ball_lt_top.ne).trans (h t ht)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem corrected_ratio_approx {σ B s e : ℝ} {p : E} {μ : Measure E}
    (hs : 0 < s) (hsm : s * (‖p‖ + s) ≤ e ^ 2)
    (he : 0 < e) (he' : e ≤ 1/2) (heB : 2 * e * B ≤ σ / 4)
    (hB : ∀ r > 0, μ.real (ball p r) / (Real.pi * r ^ 2) ≤ B)
    (r : ℝ) (hr : r ∈ Ioc 0 s) :
    let f := μ.real (ball p r) / (Real.pi * r ^ 2)
    let w := Real.exp (((‖p‖ + 1) / 2) * r)
    w ≤ 2 ∧ f ≤ w * f ∧ w * f ≤ f + σ / 4 := by
  let x := ((‖p‖ + 1) / 2) * r
  have hse : s ≤ e := by nlinarith [mul_nonneg hs.le (norm_nonneg p)]
  have hx : 0 ≤ x := by have := hr.1; unfold x; positivity
  have hxe : x ≤ e := by
    have hh := mul_le_mul_of_nonneg_left hr.2 (norm_nonneg p)
    unfold x
    nlinarith [hr.2, mul_nonneg he.le (show 0 ≤ 1 - e by linarith)]
  have hw : Real.exp x - 1 ≤ 2 * e := by
    have h := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg hx]; linarith)
    rw [abs_of_nonneg hx] at h
    linarith [(le_abs_self _).trans h]
  have h0 := Real.one_le_exp_iff.mpr hx
  have hf : 0 ≤ μ.real (ball p r) / (Real.pi * r ^ 2) := by positivity
  refine ⟨show Real.exp x ≤ 2 by linarith, le_mul_of_one_le_left hf h0, ?_⟩
  have hle := (mul_le_mul hw (hB r hr.1) hf (by positivity)).trans heB
  rw [sub_mul, one_mul] at hle
  exact (sub_le_iff_le_add'.mp hle)

/-- At a controlled fraction of any prescribed scale the actual open and
closed ball masses have nearly constant normalized ratios. -/
public theorem exists_gaussian_area_ratio_window {D σ κ : ℝ}
    (hσ : 0 < σ) (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    ∃ c > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E]
        {μ ν : ℝ → Measure E} {y : E} {T d : ℝ}
        {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ}
        {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E},
      HasIntegralGaussianBlowup μ y T ν W A θ τ P d → d ≤ D →
      ∀ p ∈ (ν (-1)).support, ∀ {s : ℝ}, 0 < s → s * (‖p‖ + s) ≤ ε₀ →
      ∃ a : ℝ, c * s ≤ a ∧ 2 * a ≤ s ∧
        ∃ b : ℝ, 1/2 ≤ b ∧ b ≤ (⌈gaussianBallGrowthConstant * |D| + 1⌉₊ : ℝ) ∧
          ∀ r ∈ Icc (κ * a) (2 * a),
            Real.pi * (b - σ) * r ^ 2 < (ν (-1)).real (ball p r) ∧
            (ν (-1)).real (closedBall p r) < Real.pi * (b + σ) * r ^ 2 := by
  let B := gaussianBallGrowthConstant * |D| + 1
  have hC : 0 < gaussianBallGrowthConstant := by unfold gaussianBallGrowthConstant; positivity
  have hB : 0 < B := by unfold B; positivity
  let e := min (1/2 : ℝ) (σ / (8 * B))
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1/2 := min_le_left _ _
  have heB : 2 * e * B ≤ σ / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < 8 * B)).mp
      (show e ≤ σ / (8 * B) from min_le_right _ _)
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (B / (σ / 2))
  rw [div_lt_iff₀ (by positivity : 0 < σ / 2)] at hN
  let q := κ / 4
  have hq : 0 < q := div_pos hκ.1 (by norm_num)
  have hq' : q ≤ 1 := by unfold q; linarith [hκ.2]
  refine ⟨q ^ N / 4, by positivity, e ^ 2, by positivity, ?_⟩
  intro E _ _ _ _ _ μ ν y T d W A θ τ P h hd p hp s hs hsm
  have hse : s ≤ e := by nlinarith [mul_nonneg hs.le (norm_nonneg p)]
  have hs1 : s < 1 := by linarith
  have : W.Regular := h.2.1
  have hW := h.2.2.2.1
  have : IsFiniteMeasureOnCompacts (ν (-1)) := by
    rw [← hW]
    exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let f (r : ℝ) := (ν (-1)).real (ball p r) / (Real.pi * r ^ 2)
  let w (r : ℝ) := Real.exp (((‖p‖ + 1) / 2) * r)
  have hf (r : ℝ) : 0 ≤ f r := by unfold f; positivity
  have hb (r : ℝ) (hr : 0 < r) : f r ≤ B := by
    have hm := (measureReal_mono ball_subset_closedBall measure_closedBall_lt_top.ne).trans
      (h.closedBall_mass_le p hr)
    have hcd := mul_le_mul_of_nonneg_left (hd.trans (le_abs_self _)) hC.le
    have hc : gaussianBallGrowthConstant * d ≤ B * Real.pi := by
      apply le_trans _ (le_mul_of_one_le_right hB.le (by linarith [Real.pi_gt_three]))
      unfold B
      linarith
    apply (div_le_iff₀ (by positivity : 0 < Real.pi * r ^ 2)).mpr
    rw [← mul_assoc]
    exact hm.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  have hratio (r : ℝ) (hr : r ∈ Ioc 0 s) :
      w r ≤ 2 ∧ f r ≤ w r * f r ∧ w r * f r ≤ f r + σ / 4 :=
    corrected_ratio_approx hs hsm he he' heB hb _ hr
  have hmon : MonotoneOn (fun r ↦ w r * f r) (Ioo 0 1) := by
    unfold w f
    rw [← hW]
    exact h.2.2.1.corrected_ratio_mono p
  have hnear (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) (hu : u ≤ s) :
      f r ≤ f u + σ / 4 := by
    have hu' := hr.trans_le hru
    exact (hratio r ⟨hr, hru.trans hu⟩).2.1.trans
      ((hmon ⟨hr, (hru.trans hu).trans_lt hs1⟩ ⟨hu', hu.trans_lt hs1⟩ hru).trans
        (hratio u ⟨hu', hu⟩).2.2)
  let t (n : ℕ) := q ^ n * s
  have ht (n : ℕ) : t n ∈ Ioc 0 s :=
    ⟨by unfold t; positivity, mul_le_of_le_one_left hs.le (pow_le_one₀ hq.le hq')⟩
  obtain ⟨n, hn, hdrop⟩ := exists_small_ratio_drop hN (fun n ↦ f (t n))
    (fun _ ↦ hf _) (hb _ (ht 0).1)
  have htn := ht n
  have htpos := htn.1
  have htlow : 1 / 2 ≤ f (t n) := by
    obtain ⟨hnat, hden, _⟩ := h.2.2.2.2.2.2.1 p (by rw [hW]; exact hp)
    obtain ⟨m, hm, hm'⟩ := hnat
    have hθ : 1 ≤ θ p := by rw [hm']; exact_mod_cast hm
    have hmono : 1 ≤ w (t n) * f (t n) := by
      apply hθ.trans
      unfold w f
      rw [← hW]
      exact h.2.2.1.density_le_corrected_ratio hden ⟨htpos, htn.2.trans_lt hs1⟩
    linarith [mul_le_mul_of_nonneg_right (hratio _ htn).1 (hf (t n))]
  refine ⟨t n / 4, ?_, by linarith [htn.2], f (t n), htlow,
    (hb _ htpos).trans (Nat.le_ceil B), ?_⟩
  · have hpw := pow_le_pow_of_le_one hq.le hq' hn
    unfold t
    linarith [mul_le_mul_of_nonneg_right hpw hs.le]
  intro r hr
  have htr : t (n + 1) ≤ r := by
    have heq : t (n + 1) = κ * (t n / 4) := by unfold t q; rw [pow_succ]; ring
    exact heq.trans_le hr.1
  have hrp := (ht (n + 1)).1.trans_le htr
  have hrt : r < t n := by linarith [hr.2]
  constructor
  · have hlow : f (t n) - σ < f r := by
      linarith [hnear _ _ (ht (n+1)).1 htr (hrt.le.trans htn.2)]
    rw [mul_comm Real.pi, mul_assoc]
    exact (lt_div_iff₀ (by positivity : 0 < Real.pi * r ^ 2)).mp hlow
  · apply lt_of_le_of_lt (upper_closedBall_of_open_ratio (p := p) (μ := ν (-1))
      (b := f (t n) + σ / 4) hrt ?_)
    · exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith) Real.pi_pos)
        (sq_pos_of_pos hrp)
    intro u hu
    have hup := hrp.trans hu.1
    rw [mul_comm Real.pi, mul_assoc]
    exact (div_le_iff₀ (by positivity : 0 < Real.pi * u ^ 2)).mp
      (hnear _ _ hup hu.2.le htn.2)

end LeanGeometry.Ilmanen1995
