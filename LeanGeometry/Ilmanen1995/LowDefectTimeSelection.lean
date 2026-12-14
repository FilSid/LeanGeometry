module

public import LeanGeometry.Ilmanen1995.ParabolicDefectEnergy
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Simultaneous selection of low-defect times on expanding balls -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-- From vanishing spacetime energy on every fixed negative window and
ball, extract low-energy slices approaching a specified negative time
from the left. The radius increases while the time window shrinks, and
the same selected times work for every fixed radius. -/
public theorem exists_lowDefectTime_subsequence
    (D : ℕ → ℝ → ℝ → ℝ≥0∞) (hMono : ∀ j t, Monotone (D j t))
    {s : ℝ}
    (hEnergy : ∀ (a : ℝ), a < s → ∀ (R : ℝ), 0 < R →
      Tendsto (fun j ↦ ∫⁻ t in Ioc a s, D j t R) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (t : ℕ → ℝ), StrictMono φ ∧
      (∀ j : ℕ, t j ∈ Ioc (s - 1 / ((j : ℝ)+1)) s) ∧ Tendsto t atTop (𝓝 s) ∧
      ∀ R : ℝ, Tendsto (fun j ↦ D (φ j) (t j) R) atTop (𝓝 0) := by
  classical
  let e (j : ℕ) : ℝ := 1 / ((j : ℝ)+1)
  have he (j : ℕ) : 0 < e j := by dsimp only [e]; positivity
  have hSmall (j : ℕ) : ∃ n : ℕ, ∀ i ≥ n,
      (∫⁻ t in Ioc (s-e j) s, D i t ((j : ℝ)+1)) < ENNReal.ofReal ((e j)^2) := by
    apply eventually_atTop.mp
    refine (hEnergy (s-e j) (sub_lt_self _ (he j)) _ (by positivity)).eventually
      (eventually_lt_nhds (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (he j))))
  choose n hn using hSmall
  let φ : ℕ → ℕ := Nat.rec (n 0) (fun j i ↦ max (i+1) (n (j+1)))
  have hφ (j : ℕ) : n j ≤ φ j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  have hStrict : StrictMono φ :=
    strictMono_nat_of_lt_succ (fun j ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
  have hTime (j : ℕ) : ∃ t ∈ Ioc (s-e j) s, D (φ j) t ((j : ℝ)+1) < ENNReal.ofReal (e j) := by
    by_contra h
    have hlarge (t : ℝ) (ht : t ∈ Ioc (s-e j) s) :
        ENNReal.ofReal (e j) ≤ D (φ j) t ((j : ℝ)+1) :=
      le_of_not_gt (fun ht' ↦ h ⟨t, ht, ht'⟩)
    have hLe := setLIntegral_mono' (μ := (volume : Measure ℝ)) measurableSet_Ioc hlarge
    rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,
      show s - (s - e j) = e j by ring, ← ENNReal.ofReal_mul (he j).le, ← pow_two] at hLe
    exact not_lt_of_ge hLe (hn j (φ j) (hφ j))
  choose t ht hD using hTime
  have h0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htlim : Tendsto t atTop (𝓝 s) := by
    have hLo : Tendsto (fun j ↦ s-e j) atTop (𝓝 s) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := s)).sub h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLo tendsto_const_nhds
      (fun j ↦ (ht j).1.le) (fun j ↦ (ht j).2)
  refine ⟨φ,t,hStrict,ht,htlim,?_⟩
  intro R
  have hR : ∀ᶠ j : ℕ in atTop, R ≤ (j : ℝ)+1 := by
    obtain ⟨m, hm⟩ := exists_nat_ge R
    filter_upwards [eventually_ge_atTop m] with j hj
    exact hm.trans ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h0)
    (.of_forall fun _ ↦ zero_le)
  filter_upwards [hR] with j hj using (hMono (φ j) (t j) hj).trans (hD j).le

/-- Low-defect time selection for the actual parabolic material measure
and squared residual. Choosing the canonical time \(-1\) and taking the
subsequence are both compatible with the previously extracted area limit. -/
public theorem exists_parabolic_lowDefectTime_subsequence
    {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : E) (T : ℝ) (scales : ℕ → ℝ) (F : ℝ × M → E) (μ : ℝ → Measure M)
    (δ : ℝ × M → ℝ)
    (hEnergy : ∀ a < (-1 : ℝ), ∀ R > 0,
      Tendsto (fun j ↦ parabolicDefectBallEnergy y T (scales j) F μ δ a (-1) R) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (t : ℕ → ℝ), StrictMono φ ∧
      (∀ j : ℕ, t j ∈ Ioc (-1 - 1 / ((j : ℝ)+1)) (-1)) ∧ Tendsto t atTop (𝓝 (-1)) ∧
      ∀ R : ℝ, Tendsto (fun j ↦
        ∫⁻ x in {x | parabolicMaterialPosition y T (scales (φ j)) F (t j,x) ∈ Metric.ball 0 R},
          ENNReal.ofReal (parabolicMaterialSquaredDefect T (scales (φ j)) δ (t j,x))
            ∂(parabolicMaterialMeasure T (scales (φ j)) μ (t j))) atTop (𝓝 0) := by
  apply exists_lowDefectTime_subsequence _ _ hEnergy
  intro j t R S hRS
  let G (x : M) := parabolicMaterialPosition y T (scales j) F (t,x)
  have hSub : G ⁻¹' Metric.ball 0 R ⊆ G ⁻¹' Metric.ball 0 S :=
    preimage_mono (Metric.ball_subset_ball hRS)
  exact lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl

end LeanGeometry.Ilmanen1995
