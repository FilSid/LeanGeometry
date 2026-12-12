module

public import LeanGeometry.GMT.QValued.DLSApproxCover
public import LeanGeometry.GMT.QValued.DLSIntrinsicMetric
public import LeanGeometry.GMT.QValued.DLSProbeSobolev
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import LeanGeometry.GMT.QValued.LipschitzSobolev

/-! # Probe gradients, locality and pointwise maximal control -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Metric Set Topology Module TopologicalSpace
open TauCeti
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {p : ℝ≥0∞} {Ω : Opens (Source m)}
    {T : ℕ → Sym (Source n) Q} {u v : DLSProbeData (Ω : Set (Source m)) p} {f g : Source m → Sym (Source n) Q}
local notation "μ" => volume.restrict (Ω : Set (Source m))

/-- For integrable scalar distance probes, lower the exponent to one
without changing their partial derivatives. -/
theorem RepresentsDLSMap.probe_one (hbd : Bornology.IsBounded (Ω : Set (Source m)))
    (hf : RepresentsDLSMap T f u) (i : ℕ) :
    ∃ w : W1p volume Ω 1,
      (W1p.value w : Source m → ℝ) =ᵐ[μ] (fun x => matchingDist (f x) (T i)) ∧
      ∀ j, (fun x => W1p.gradient w x j) =ᵐ[μ] (u (some j)).entry i := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  obtain ⟨b,hb⟩ := hf.1.2.2
  obtain ⟨w,hw,hw'⟩ := dls_w1p_of_weak_partials_all (Ω := Ω)
    ((hb.2 (T i)).1.mono_exponent hf.1.1)
    (fun j => (Lp.memLp ((u (some j)).entry i)).mono_exponent hf.1.1)
    (fun j => hf.2.2 j i)
  exact ⟨w,by rwa [W1p.valueL_apply] at hw,hw'⟩

/-- A pair of Sobolev maps has zero difference in every derivative
row almost everywhere on its coincidence set. -/
theorem RepresentsDLSMap.gap_zero_on_eq (hbd : Bornology.IsBounded (Ω : Set (Source m)))
    (hf : RepresentsDLSMap T f u) (hg : RepresentsDLSMap T g v) (j : Fin m) :
    ∀ᵐ x ∂μ, f x = g x → (u (some j)).gap (v (some j)) x = 0 := by
  have H (i : ℕ) : ∀ᵐ x ∂μ, f x = g x →
      (u (some j)).entry i x = (v (some j)).entry i x := by
    obtain ⟨w,hw,hd⟩ := hf.probe_one hbd i
    obtain ⟨z,hz,hz'⟩ := hg.probe_one hbd i
    filter_upwards [hw,hz,hd j,hz' j,W1p.gradient_ae_eq_on_eq ENNReal.one_ne_top w z]
      with x hx hx' hy hy' he heq
    rw [← hy,← hy',he (by rw [hx,hx',heq])]
  filter_upwards [ae_all_iff.mpr H, (u (some j)).gap_ae (v (some j))] with x hx hx' he
  simp [hx',fun i => hx i he]

private theorem entry_envelope (r : DLSProbeRow p μ) (i : ℕ) :
    ∀ᵐ x ∂μ, |r.entry i x| ≤ r.envelope x := by
  filter_upwards [(Lp.coeFn_le _ _).mpr (r.entry_le i),Lp.coeFn_abs (r.entry i)] with x hx h
  exact h.symm.trans_le hx

/-- Uniform estimate for all probe gradients as in DLS (4.7). -/
theorem RepresentsDLSMap.probe_one_le (hbd : Bornology.IsBounded (Ω : Set (Source m)))
    (hT : DenseRange T) (hf : RepresentsDLSMap T f u) (i : ℕ) :
    ∃ w : W1p volume Ω 1,
      (W1p.value w : Source m → ℝ) =ᵐ[μ] (fun x => matchingDist (f x) (T i)) ∧
      ∀ᵐ x ∂μ, ‖W1p.gradient w x‖ ≤ dlsDerivativeSize u x := by
  obtain ⟨w,hw,hd⟩ := hf.probe_one hbd i
  refine ⟨w,hw,?_⟩
  have H := hf.derivativeSize_eq Ω.isOpen hbd hT (hf.least Ω.isOpen hbd hT)
  filter_upwards [H,ae_all_iff.mpr hd,
    ae_all_iff.mpr (fun j => entry_envelope (Ω := Ω) (u (some j)) i),
    ae_all_iff.mpr (fun j => (u (some j)).envelope_ae)] with x hx hd' hb he
  rw [hx,EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  rw [hd',Real.norm_eq_abs,← he j]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb j) 2

/-- In one coordinate the derivative contribution of the difference
is bounded by the input derivative size plus the Lipschitz constant. -/
theorem RepresentsDLSMap.gap_le_size_add (hbd : Bornology.IsBounded (Ω : Set (Source m)))
    (hT : DenseRange T) (hf : RepresentsDLSMap T f u) (hg : RepresentsDLSMap T g v)
    {K : ℝ≥0} (hl : LipschitzWith K g) (j : Fin m) :
    ∀ᵐ x ∂μ, |(u (some j)).gap (v (some j)) x| ≤ dlsDerivativeSize u x + K := by
  have hK := (hg.least Ω.isOpen hbd hT).2 (fun _ _ => K)
    (memMetricSobolev_of_lipschitz Ω Ω.isOpen hbd (K := K) hl.dist_le_mul p hf.1.1).2 j
  have hd := hf.derivativeSize_eq Ω.isOpen hbd hT (hf.least Ω.isOpen hbd hT)
  filter_upwards [(u (some j)).gap_ae (v (some j)),hd,hK,
    ae_all_iff.mpr (entry_envelope (Ω := Ω) (u (some j))),
    ae_all_iff.mpr (entry_envelope (Ω := Ω) (v (some j))),
    (u (some j)).envelope_ae,(v (some j)).envelope_ae,
    (Lp.coeFn_le _ _).mpr ((u (some j)).gap_nonneg (v (some j))),
    Lp.coeFn_zero ℝ p μ] with x hx hs hk hu hv hu' hv' hn hz
  rw [hz] at hn
  rw [abs_of_nonneg hn,hx,hs]
  apply ciSup_le
  intro i
  refine (abs_sub _ _).trans (add_le_add ((hu i).trans ?_) ((hv i).trans (hv'.trans_le hk)))
  rw [hu']
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j =>
    (⨆ i, |(u (some j)).entry i x|)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

/-- The maximal bound with respect to ambient volume controls the local
integrals of a probe gradient. Outside Ω the common majorant is zero. -/
theorem dls_local_gradient_of_maximal (hbd : Bornology.IsBounded (Ω : Set (Source m)))
    {w : W1p volume Ω 1} {b : Source m → ℝ} (hb : Integrable b μ)
    (hgrad : ∀ᵐ x ∂μ, ‖W1p.gradient w x‖ ≤ b x)
    {t : ℝ≥0} {x : Source m}
    (hx : maximalFunction volume ((Ω : Set (Source m)).indicator b) x ≤ t) :
    DLSLocalGradient w x (volume.real (ball (0 : Source m) 1) * (t : ℝ)) := by
  intro r hr
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  let B := ball x r
  let S := (Ω : Set (Source m)) ∩ B
  have hs : S ⊆ Ω := inter_subset_left
  have hi := (((Lp.memLp (W1p.gradient w)).integrable (by simp)).norm)
  have hbi : IntegrableOn b S := IntegrableOn.mono_set hb hs
  have h := (setLAverage_le_maximalFunction volume
    ((Ω : Set (Source m)).indicator b) x hr).trans hx
  rw [setLAverage_eq,ENNReal.div_le_iff (measure_ball_pos volume x hr).ne'
    measure_ball_lt_top.ne] at h
  have he : ∫⁻ y in B, ‖(Ω : Set (Source m)).indicator b y‖ₑ =
      ∫⁻ y in S, ‖b y‖ₑ := by
    rw [← Measure.restrict_restrict Ω.isOpen.measurableSet,← lintegral_indicator
      Ω.isOpen.measurableSet]
    exact lintegral_congr fun y => by by_cases hy : y ∈ Ω <;> simp [hy]
  rw [he,← ofReal_integral_norm_eq_lintegral_enorm hbi] at h
  refine (integral_mono_ae (hi.mono_measure (Measure.restrict_mono hs le_rfl)) hbi.norm
    ?_).trans ?_
  · filter_upwards [hgrad.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))] with y hy
    rw [Real.norm_eq_abs]
    exact hy.trans (le_abs_self _)
  have H := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne) h
  rw [ENNReal.toReal_ofReal (by positivity),Measure.addHaar_ball_of_pos volume x hr,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (by positivity)] at H
  exact H.trans_eq (by rw [measureReal_def]; ring)

end LeanGeometry.QValued
