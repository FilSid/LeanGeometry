module

public import LeanGeometry.GMT.QValued.DLSMetricTraceAll
public import LeanGeometry.GMT.QValued.DLSExtrinsic
import LeanGeometry.GMT.QValued.DLSTraceLayer

/-! # Fixed traces under DLS weak convergence

DLS Definition 2.9, Proposition 2.10 and Proposition 4.5. The exponent in
the fixed-trace class agrees with the convergence exponent. We test each
distance function and use the boundary layer estimate, which requires
strictly more than one derivative integrability exponent.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set TauCeti
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {p : ℝ≥0∞} {E : Type*} [NormedAddCommGroup E]

/-- Definition 2.9 expressed with Lᵖ norms. At infinity both bounds use
the essential supremum. The gradient bounds are the least ones from
Definition 0.5. -/
@[expose] def DLSWeakConvergence (Ω : Set (Source m)) (p : ℝ≥0∞)
    (u : ℕ → Source m → Sym E Q) (f : Source m → Sym E Q) : Prop :=
  (∀ k, MemMetricSobolev Ω p (u k)) ∧ MemMetricSobolev Ω p f ∧
  Tendsto (fun k => eLpNorm (fun x => matchingDist (u k x) (f x)) p (volume.restrict Ω))
    atTop (𝓝 0) ∧
  ∃ C : ℝ≥0, ∀ k, ∃ b, IsLeastSobolevBound Ω p (u k) b ∧
    eLpNorm (dlsGradientSize b) p (volume.restrict Ω) ≤ C

variable {Ω : Opens (Source (n+1))} [Fact (1 ≤ p)]
local notation "X" => Source (n+1)
local notation "𝓥" => volume.restrict (Ω : Set X)
local notation "ν" => dlsBoundaryMeasure Ω

set_option maxHeartbeats 600000 in
/-- Scalar fixed traces are preserved even with only L¹ convergence
of the functions, provided the gradients are bounded in Lᵖ, p > 1. -/
theorem dls_scalar_trace_closed (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (hp : 1 < p)
    (u : ℕ → W1p volume Ω p) (w : W1p volume Ω p) (a : X → ℝ)
    (ha : ∀ k, (dlsScalarTraceAt h hb p (u k) : X → ℝ) =ᵐ[ν] a)
    {B : ℝ} (hg : ∀ k, ‖W1p.gradient (u k)‖ ≤ B)
    (hv : Tendsto (fun k => (eLpNorm (W1p.value (u k - w)) 1 𝓥).toReal) atTop (𝓝 0)) :
    (dlsScalarTraceAt h hb p w : X → ℝ) =ᵐ[ν] a := by
  let : IsFiniteMeasure (ν) := h.finite_boundary hb
  let L := dlsScalarTraceAt h hb p
  let D := L (u 0 - w)
  have he (k : ℕ) : L (u k - w) = D := by
    unfold D
    rw [map_sub,map_sub,show L (u k) = L (u 0) from Lp.ext ((ha k).trans (ha 0).symm)]
  have hle (ε : ℝ) (hε : 0 < ε) : (eLpNorm D 1 ν).toReal ≤
      ‖dlsScalarTraceAt h hb 1‖ * (ε * (B + ‖W1p.gradient w‖)) := by
    obtain ⟨C,_,hc⟩ := dls_trace_layer_estimate h hb hp hε
    have ht := ((hv.const_mul C).add_const (ε * (B + ‖W1p.gradient w‖))).const_mul
      ‖dlsScalarTraceAt h hb 1‖
    simp only [mul_zero,zero_add] at ht
    apply ge_of_tendsto' ht
    intro k
    rw [← he k]
    apply (hc _).trans
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (by
        rw [W1p.gradient_sub]
        exact (norm_sub_le _ _).trans (add_le_add (hg k) le_rfl)) hε.le)) (norm_nonneg (dlsScalarTraceAt h hb 1))
  have hz : (eLpNorm D 1 ν).toReal ≤ 0 := by
    have ht := ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).mul_const (B + ‖W1p.gradient w‖)).const_mul ‖dlsScalarTraceAt h hb 1‖
    simp only [zero_mul,mul_zero] at ht
    exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε hε => hle ε hε)
  have hfin := ((Lp.memLp D).mono_exponent hp.le).eLpNorm_ne_top
  have hD : D = 0 := by
    apply Lp.ext
    have heq := (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hz ENNReal.toReal_nonneg)
    exact ((eLpNorm_eq_zero_iff one_ne_zero).mp (heq.resolve_right hfin)).trans
      (Lp.coeFn_zero _ _ _).symm
  unfold D at hD
  rw [map_sub,sub_eq_zero] at hD
  change (L w : X → ℝ) =ᵐ[ν] a
  rw [← hD]
  exact ha 0


private theorem probe_bound {f : X → Sym E Q} {b : Fin (n+1) → X → ℝ}
    (hb : IsSobolevBound Ω p f b) (T : Sym E Q) :
    ∃ w : W1p volume Ω p, (W1p.valueL w : X → ℝ) =ᵐ[𝓥] (fun x => matchingDist (f x) T) ∧
      eLpNorm (W1p.gradient w) p 𝓥 ≤ eLpNorm (dlsGradientSize b) p 𝓥 := by
  choose g hg hd hle using (hb.2 T).2
  obtain ⟨w,hw,hg'⟩ := dls_w1p_of_weak_partials_all (Ω := Ω) (hb.2 T).1 hg hd
  refine ⟨w,hw,eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_⟩
  filter_upwards [ae_all_iff.mpr hle,ae_all_iff.mpr hg'] with x hx he
  rw [EuclideanSpace.norm_eq,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  unfold dlsGradientSize
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [he j,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hx j) _

private theorem probe_limit (hb : IsBounded (Ω : Set X))
    {f : X → Sym E Q} {u : ℕ → X → Sym E Q} (T : Sym E Q)
    {v : ℕ → W1p volume Ω p} {w : W1p volume Ω p}
    (hv : ∀ k, (W1p.valueL (v k) : X → ℝ) =ᵐ[𝓥] fun x => matchingDist (u k x) T)
    (hw : (W1p.valueL w : X → ℝ) =ᵐ[𝓥] fun x => matchingDist (f x) T)
    (hl : Tendsto (fun k => eLpNorm (fun x => matchingDist (u k x) (f x)) p 𝓥) atTop (𝓝 0)) :
    Tendsto (fun k => (eLpNorm (W1p.value (v k - w)) 1 𝓥).toReal) atTop (𝓝 0) := by
  let : IsFiniteMeasure (𝓥) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hl' : Tendsto (fun k => eLpNorm (W1p.value (v k - w)) p 𝓥) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => bot_le) (fun k => eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    rw [← W1p.valueL_apply,map_sub]
    filter_upwards [hv k,hw,Lp.coeFn_sub (W1p.valueL (v k)) (W1p.valueL w)] with x hx hy he
    rw [he,Pi.sub_apply,hx,hy,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (abs_dist_sub_le (u k x) (f x) T).trans (le_abs_self _)
  let r := 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal
  have hfin : (𝓥) univ ^ r ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg _ (measure_ne_top _ _)
    by_cases ht : p = ⊤
    · simp [r,ht]
    have hp : 1 ≤ p.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top ht).mpr (Fact.out : 1 ≤ p)
    simpa only [r,ENNReal.toReal_one,div_one,sub_nonneg] using
      (div_le_one (zero_lt_one.trans_le hp)).mpr hp
  have ht := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl').mul_const
    ((𝓥) univ ^ r).toReal
  rw [ENNReal.toReal_zero,zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => ENNReal.toReal_nonneg) (fun k => ?_)
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p)
    (Lp.aestronglyMeasurable (W1p.value (v k - w)))
  have hz := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp _).eLpNorm_ne_top hfin) hh
  rw [ENNReal.toReal_mul] at hz
  exact hz

/-- DLS Propositions 2.10 and 4.5 with the same p in the space and
the convergence. Includes the L∞ interpretation of Definition 2.9. -/
theorem DLSWeakConvergence.trace_closed [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : ℕ → X → Sym E Q} {f a : X → Sym E Q}
    (hl : DLSWeakConvergence Ω p u f) (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (hp : 1 < p)
    (ha : ∀ k, HasSobolevTraceAt Ω p (u k) a) : HasSobolevTraceAt Ω p f a := by
  obtain ⟨_,hf,ht,B,hB⟩ := hl
  obtain ⟨c,hc,_⟩ := h.trace_exists_at hb hf
  apply hc.congr_boundary
  apply boundary_ae_eq_iff_probes.mpr
  intro T
  obtain ⟨b,hb'⟩ := hf.2.2
  obtain ⟨w,hw,_⟩ := probe_bound hb' T
  choose d hd hd' using hB
  choose v hv hg using fun k => probe_bound (hd k).1 T
  have ht' (k : ℕ) : (dlsScalarTraceAt h hb p (v k) : X → ℝ) =ᵐ[ν]
      fun x => matchingDist (a x) T :=
    (dls_ballAverage_iff_trace_all h hb (hv k)).mp ((ha k).2.2 T)
  have hg' (k : ℕ) : ‖W1p.gradient (v k)‖ ≤ B := by
    rw [Lp.norm_def]
    exact ENNReal.toReal_le_coe_of_le_coe ((hg k).trans (hd' k))
  exact ((dls_ballAverage_iff_trace_all h hb hw).mp (hc.2.2 T)).symm.trans
    (dls_scalar_trace_closed h hb hp v w _ ht' hg' (probe_limit hb T hv hw ht))

end LeanGeometry.QValued
