module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import LeanGeometry.Analysis.RescaledPotentialGrowthMatrix
import Mathlib.MeasureTheory.Measure.Filter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The largest almost everywhere order of a family of densities

Local rescalings of a determinant density have positive limits at their
individual ranks. The least almost everywhere upper bound for the ranks
gives a common normalization with nonzero limiting integral. Only the
finite-parameter densities need to be measurable.
-/

public section
namespace LeanGeometry
open Filter MeasureTheory Set Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem exists_maximal_order (hμ : μ ≠ 0) {r : X → ℕ} {n : ℕ}
    (hr : ∀ x, r x ≤ n) :
    ∃ d : ℕ, d ≤ n ∧ (∀ᵐ x ∂μ, r x ≤ d) ∧ ∃ᶠ x in ae μ, r x = d := by
  classical
  let h : ∃ k, ∀ᵐ x ∂μ, r x ≤ k := ⟨n,ae_of_all _ hr⟩
  let d := Nat.find h
  have hd : ∀ᵐ x ∂μ, r x ≤ d := Nat.find_spec h
  refine ⟨d, Nat.find_min' h (ae_of_all _ hr), hd, ?_⟩
  intro hbad
  have hlt : ∀ᵐ x ∂μ, r x < d := by
    filter_upwards [hd,hbad] with x hx hne
    exact hx.lt_of_ne hne
  have : (ae μ).NeBot := ae_neBot.mpr hμ
  obtain ⟨x,hx⟩ := hlt.exists
  have hpred : ∀ᵐ x ∂μ, r x ≤ d - 1 := hlt.mono fun _ h' ↦ Nat.le_sub_one_of_lt h'
  exact (Nat.not_le_of_lt (Nat.sub_lt (Nat.zero_le _ |>.trans_lt hx) one_pos))
    (Nat.find_min' h hpred)

private theorem positive_integral_of_frequent {f : X → ℝ} (hf : Integrable f μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ f x) (hp : ∃ᶠ x in ae μ, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  by_contra! h
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hf).mp
    (le_antisymm h (integral_nonneg_of_ae hn))
  obtain ⟨x,hx,hz⟩ := (hp.and_eventually he).exists
  exact hx.ne' hz

private theorem ae_eq_of_integral_saturation {w f : X → ℝ}
    (hw : Integrable w μ) (hf : Integrable f μ)
    (hle : ∀ᵐ x ∂μ, f x ≤ w x) (he : (∫ x, w x ∂μ) ≤ ∫ x, f x ∂μ) :
    f =ᵐ[μ] w := by
  have hz : (∫ x, (w - f) x ∂μ) = 0 := by
    rw [integral_sub' hw hf]
    exact sub_eq_zero.mpr (le_antisymm he (integral_mono_ae hf hw hle))
  have hn : 0 ≤ᵐ[μ] w - f := hle.mono fun _ hx ↦ sub_nonneg.mpr hx
  exact ((integral_eq_zero_iff_of_nonneg_ae hn (hw.sub hf)).mp hz).mono
    fun _ hx ↦ (sub_eq_zero.mp hx).symm

private theorem eventually_small_positive : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioc (0 : ℝ) 1 := by
  filter_upwards [eventually_mem_nhdsWithin, (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with u hu hu'
  exact ⟨hu,hu'.le⟩

/-- Choose the least common order d with a nonzero finite leading
coefficient. If the limiting mass saturates its pointwise majorant,
then the normalized densities converge to that majorant almost everywhere.
Local orders and their leading coefficients can be chosen pointwise. -/
theorem exists_normalized_density_limit {D : ℝ → X → ℝ} {w : X → ℝ} {n : ℕ}
    (hμ : μ ≠ 0) (hw : Integrable w μ)
    (hD : ∀ u ∈ Ioc (0 : ℝ) 1, Integrable (D u) μ)
    (hr : ∀ x, ∃ r : ℕ, r ≤ n ∧ ∃ c : ℝ, 0 < c ∧
      (∀ u ∈ Ioc (0 : ℝ) 1, u ^ r * D u x / u ^ n ∈ Icc 0 (w x)) ∧
      Tendsto (fun u : ℝ ↦ u ^ r * D u x / u ^ n) (𝓝[>] 0) (𝓝 c)) :
    ∃ d : ℕ, d ≤ n ∧ ∃ L : ℝ, 0 < L ∧
      Tendsto (fun u : ℝ ↦ u ^ d * (∫ x, D u x ∂μ) / u ^ n) (𝓝[>] 0) (𝓝 L) ∧
      ((∫ x, w x ∂μ) ≤ L → ∀ᵐ x ∂μ,
        Tendsto (fun u : ℝ ↦ u ^ d * D u x / u ^ n) (𝓝[>] 0) (𝓝 (w x))) := by
  classical
  choose r hr hc using hr
  choose c hpos hb ht using hc
  obtain ⟨d,hd,hmax,hfreq⟩ := exists_maximal_order hμ hr
  let f (x : X) := (0 : ℝ) ^ (d - r x) * c x
  let A (u : ℝ) (x : X) := if u ∈ Ioc (0 : ℝ) 1 then u ^ d * D u x / u ^ n else 0
  have hA (u : ℝ) : Integrable (A u) μ := by
    by_cases hu : u ∈ Ioc (0 : ℝ) 1
    · simpa only [A, ite_eq_left hu] using ((hD u hu).const_mul (u ^ d)).div_const (u ^ n)
    simp only [A, ite_eq_right hu]
    exact integrable_zero _ _ _
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun u ↦ A u x) (𝓝[>] 0) (𝓝 (f x)) := by
    filter_upwards [hmax] with x hx
    exact (tendsto_higher_ratio_order hx (ht x)).congr'
      (eventually_small_positive.mono fun u hu ↦ (ite_eq_left hu).symm)
  have hall (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) (x : X) (hx : r x ≤ d) :
      A u x ∈ Icc 0 (w x) := by
    have he : A u x = u ^ (d - r x) * (u ^ r x * D u x / u ^ n) := by
      unfold A
      rw [ite_eq_left hu, ← mul_div_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hx]
    rw [he]
    obtain ⟨hn,hle⟩ := hb x u hu
    exact ⟨mul_nonneg (pow_nonneg hu.1.le _) hn,
      (mul_le_of_le_one_left hn (pow_le_one₀ hu.1.le hu.2)).trans hle⟩
  have hf : ∀ᵐ x ∂μ, f x ∈ Icc 0 (w x) := by
    filter_upwards [hmax,hlim] with x hx hl
    exact isClosed_Icc.mem_of_tendsto hl
      (eventually_small_positive.mono fun u hu ↦ hall u hu x hx)
  have hi : Integrable f μ := by
    refine hw.mono' (aestronglyMeasurable_of_tendsto_ae _ (fun u ↦ (hA u).1) hlim) ?_
    filter_upwards [hf] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  refine ⟨d,hd,∫ x, f x ∂μ,positive_integral_of_frequent hi (hf.mono fun _ hx ↦ hx.1) ?_,?_,?_⟩
  · exact hfreq.mono fun x hx ↦ by simpa only [f,hx,Nat.sub_self,pow_zero,one_mul] using hpos x
  · have hdom : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ, ‖A u x‖ ≤ w x := by
      filter_upwards [eventually_small_positive] with u hu
      filter_upwards [hmax] with x hx
      have h := hall u hu x hx
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2
    refine (tendsto_integral_filter_of_dominated_convergence w
      (.of_forall fun u ↦ (hA u).1) hdom hw hlim).congr' ?_
    filter_upwards [eventually_small_positive] with u hu
    simp only [A, ite_eq_left hu, integral_div, integral_const_mul]
  intro he
  filter_upwards [hlim,ae_eq_of_integral_saturation hw hi (hf.mono fun _ hx ↦ hx.2) he] with x hl hx
  rw [← hx]
  exact hl.congr' (eventually_small_positive.mono fun u hu ↦ ite_eq_left hu)

end LeanGeometry
