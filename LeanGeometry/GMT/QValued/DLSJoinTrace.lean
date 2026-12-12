module

public import LeanGeometry.GMT.QValued.DLSJoin
public import LeanGeometry.GMT.QValued.DLSEmbeddedTrace
import LeanGeometry.GMT.QValued.DLSLipschitz

/-! # Traces of products and compositions for DLS Proposition 3.6

The mean matching distance to the boundary value controls every
distance test on a union, even if the two configurations share points.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory TopologicalSpace Filter Set Metric Bornology
open scoped NNReal ENNReal Topology
attribute [local instance] matchingMetric
variable {n Q K L : ℕ} {Ω : Opens (Source (n+1))}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f a : Source (n+1) → Sym E Q}
  {g u : Source (n+1) → Sym E K} {h v : Source (n+1) → Sym E L}
local notation "X" => Source (n+1)
local notation "ν" => dlsBoundaryMeasure Ω

/-- The scalar average identities already force the required integrability
and measurability of any proposed boundary map. -/
theorem HasSobolevTrace.of_probe_averages (hΩ : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (hf : MemMetricSobolev Ω 2 f)
    (ht : ∀ T, HasBallAverageTrace Ω ν (fun x => matchingDist (f x) T)
      (fun x => matchingDist (a x) T)) : HasSobolevTrace Ω f a := by
  obtain ⟨b,hb',_⟩ := hΩ.trace_exists hb hf
  exact hb'.congr_boundary (boundary_ae_eq_iff_probes.mpr fun T => (hb'.2.2 T).unique (ht T))

/-- A short map of configurations commutes with the boundary trace. -/
theorem HasSobolevTrace.short_comp (ha : HasSobolevTrace Ω f a)
    (hΩ : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X)) (hf : MemMetricSobolev Ω 2 f)
    {G : Sym E Q → Sym E K} (hG : LipschitzWith 1 G) :
    HasSobolevTrace Ω (G ∘ f) (G ∘ a) := by
  obtain ⟨b,hb'⟩ := hf.2.2
  apply HasSobolevTrace.of_probe_averages hΩ hb ((hb'.short_comp (Ω := Ω) hb hf.1 hG).memMetric hf.1)
  intro T
  have hl : LipschitzWith 1 (fun A => matchingDist (G A) T) := by
    apply LipschitzWith.of_dist_le_mul
    intro A B
    exact (dist_dist_dist_le_left _ _ T).trans (hG.dist_le_mul A B)
  exact (ha.lipschitz_trace hb (hΩ.scalarTraceExists hb) hf hl).2

/-- Short operations on the ℓ² product commute with traces. -/
theorem HasSobolevTrace.short_binary (hu : HasSobolevTrace Ω g u) (hv : HasSobolevTrace Ω h v)
    (hΩ : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (hg : MemMetricSobolev Ω 2 g) (hh : MemMetricSobolev Ω 2 h) {R : Sym E K → Sym E L → Sym E Q}
    (hR : ∀ A B A' B', matchingDist (R A B) (R A' B') ^ 2 ≤
      matchingDist A A' ^ 2 + matchingDist B B' ^ 2) :
    HasSobolevTrace Ω (fun x => R (g x) (h x)) (fun x => R (u x) (v x)) := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set X)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨b,hb'⟩ := hg.2.2
  obtain ⟨c,hc'⟩ := hh.2.2
  have hf := (hb'.short_binary (Ω := Ω) hc' hb hg.1 hR).memMetric hg.1
  apply HasSobolevTrace.of_probe_averages hΩ hb hf
  intro T
  refine HasMeanTrace.ballAverage ?_ (dls_ae_frontier Ω) ((hf.probe_memLp T).integrable hf.1)
  filter_upwards [hu.metric_mean hb (hΩ.scalarTraceExists hb) hg,
    hv.metric_mean hb (hΩ.scalarTraceExists hb) hh] with y hy hy'
  have h0 := hy.add hy'
  rw [add_zero] at h0
  refine squeeze_zero (fun _ => average_nonneg fun _ => abs_nonneg _) (fun r => ?_) h0
  let S := ball y r ∩ (Ω : Set X)
  have hi : IntegrableOn (fun x => matchingDist (g x) (u y)) S :=
    (show IntegrableOn (fun x => matchingDist (g x) (u y)) (Ω : Set X) volume from
      (hg.probe_memLp (u y)).integrable hg.1).mono_set inter_subset_right
  have hi' : IntegrableOn (fun x => matchingDist (h x) (v y)) S :=
    (show IntegrableOn (fun x => matchingDist (h x) (v y)) (Ω : Set X) volume from
      (hh.probe_memLp (v y)).integrable hh.1).mono_set inter_subset_right
  rw [← setAverage_fun_add hi hi',setAverage_eq,setAverage_eq,smul_eq_mul,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hi.add hi')
  filter_upwards with x
  have he : dist (R (g x) (h x)) (R (u y) (v y)) ≤
      dist (g x) (u y) + dist (h x) (v y) := by
    refine le_of_sq_le_sq (le_trans (hR _ _ _ _) ?_)
      (add_nonneg dist_nonneg dist_nonneg)
    change dist (g x) (u y)^2 + dist (h x) (v y)^2 ≤ _
    nlinarith [mul_nonneg (dist_nonneg (x := g x) (y := u y)) (dist_nonneg (x := h x) (y := v y))]
  exact (dist_dist_dist_le_left _ _ T).trans he

/-- Boundary values of a union are obtained by joining the two traces. -/
theorem HasSobolevTrace.join (hu : HasSobolevTrace Ω g u) (hv : HasSobolevTrace Ω h v)
    (hΩ : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (hg : MemMetricSobolev Ω 2 g) (hh : MemMetricSobolev Ω 2 h) (hc : K + L = Q) :
    HasSobolevTrace Ω (fun x => dlsJoin hc (g x) (h x)) (fun x => dlsJoin hc (u x) (v x)) :=
  hu.short_binary hv hΩ hb hg hh (fun A B A' B' =>
    matchingDist_sq_le_add (dlsJoin_val hc A B).symm (dlsJoin_val hc A' B').symm)

end LeanGeometry.QValued
