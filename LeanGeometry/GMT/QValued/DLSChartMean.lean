module

public import LeanGeometry.GMT.QValued.DLSTraceChartMeasure
public import LeanGeometry.GMT.QValued.DLSFlatSlices
import LeanGeometry.GMT.QValued.DLSTraceCylinder
import TauCeti.Analysis.Sobolev.Trace.Kernel
import Mathlib.Tactic.Positivity

/-! # The scalar trace and its kernel in a boundary chart

Use normal slices and differentiation of tangential averages to identify
the half-space trace, pulled back to a chart, with the limit in mean over
physical balls. The two-sided surface measure comparison then detects
the zero element of the flat trace space.
-/

public section
noncomputable section
namespace LeanGeometry.QValued.DLSTraceChart
open MeasureTheory Metric Set Filter TauCeti
open scoped Topology ENNReal NNReal

variable {n : ℕ} (c : DLSTraceChart n)
local notation "P" => ℝ × Source n
local notation "H" => WithLp 2 (ℝ × Source n)
local notation "U" => normalHalfSpace (E := Source n) 0
local notation "X" => Source (n+1)

private def coords (z : P) : X := c.e (WithLp.toLp 2 z)

private theorem coords_mp : MeasurePreserving c.coords volume volume :=
  c.mp.comp (WithLp.volume_preserving_toLp ℝ (Source n))

private theorem coords_emb : MeasurableEmbedding c.coords :=
  c.e.toMeasurableEquiv.measurableEmbedding.comp
    (MeasurableEquiv.toLp 2 (ℝ × Source n)).measurableEmbedding

private theorem coords_mem (z : P) : c.coords z ∈ c.domain ↔ 0 < z.1 := by
  rw [c.mem_domain,coords,c.e.symm_apply_apply]
  rfl

private def region (y : Source n) (r : ℝ) : Set P :=
  c.coords ⁻¹' (ball (c.boundary y) r ∩ (c.domain : Set X))

private theorem region_vol (y : Source n) (r : ℝ) :
    volume (c.region y r) = volume (ball (c.boundary y) r ∩ (c.domain : Set X)) :=
  c.coords_mp.measure_preimage (isOpen_ball.inter c.domain.isOpen).measurableSet.nullMeasurableSet

private theorem region_bounds (y : Source n) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ r > 0, MeasurableSet (c.region y r) ∧
      volume (c.region y r) ≠ ∞ ∧ dlsTraceCylinder y (l*r) ⊆ c.region y r ∧
      c.region y r ⊆ dlsTraceCylinder y (L*r) := by
  obtain ⟨D,hD⟩ : ∃ D : ℝ≥0, LipschitzWith D c.coords :=
    ⟨_,c.lip.comp (WithLp.prod_lipschitzWith_toLp 2 ℝ (Source n))⟩
  have hk : (1 : ℝ) ≤ c.K := by exact_mod_cast c.one_le
  have hk' := zero_lt_one.trans_le hk
  let l := ((D : ℝ)+1)⁻¹
  have hl : 0 < l := by unfold l; positivity
  have hdl : (D : ℝ) * l < 1 := by
    unfold l
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    exact lt_add_one _
  refine ⟨l,c.K,hl,hk',fun r hr => ⟨c.coords_mp.measurable
    (isOpen_ball.inter c.domain.isOpen).measurableSet,?_,?_,?_⟩⟩
  · rw [c.region_vol]
    exact ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  · intro z hz
    have ht : z.1 ∈ Ioo 0 (l*r) := hz.1
    have hd : dist z (0,y) ≤ l*r := by
      rw [Prod.dist_eq]
      exact max_le (by simpa only [Real.dist_eq,sub_zero,abs_of_pos ht.1] using ht.2.le) hz.2
    refine ⟨mem_ball.mpr ?_,(c.coords_mem z).mpr ht.1⟩
    calc
      dist (c.coords z) (c.coords (0,y)) ≤ (D : ℝ) * dist z (0,y) := hD.dist_le_mul _ _
      _ ≤ (D : ℝ) * (l*r) := mul_le_mul_of_nonneg_left hd D.coe_nonneg
      _ < r := by rw [← mul_assoc]; exact mul_lt_of_lt_one_left hr hdl
  · intro z hz
    have ht := (c.coords_mem z).mp hz.2
    have h := (c.lip_symm.dist_le_mul (c.coords z) (c.boundary y)).trans_lt
      (mul_lt_mul_of_pos_left (mem_ball.mp hz.1) hk')
    rw [coords,boundary,c.e.symm_apply_apply,c.e.symm_apply_apply] at h
    have hu := (WithLp.dist_fst_le _ _).trans_lt h
    have hv := (WithLp.dist_snd_le _ _).trans_lt h
    change dist z.1 (0 : ℝ) < _ at hu
    rw [Real.dist_eq,sub_zero,abs_of_pos ht] at hu
    exact ⟨⟨ht,hu⟩,mem_closedBall.mpr hv.le⟩

private theorem region_average (f : X → ℝ) (y : Source n) (r : ℝ) :
    (⨍ z in c.region y r, f (c.coords z)) =
      ⨍ x in ball (c.boundary y) r ∩ (c.domain : Set X), f x := by
  rw [setAverage_eq,setAverage_eq,measureReal_def,c.region_vol]
  exact congrArg (_ • ·) (c.coords_mp.setIntegral_preimage_emb c.coords_emb f _)

/-- Pull the half-space trace back to physical coordinates. -/
def traceValue (w : W1p volume c.domain 2) : X → ℝ :=
  (W1p.halfSpaceTrace (by norm_num) 0 (c.pull w) : Source n → ℝ) ∘ c.project

theorem traceValue_memLp (w : W1p volume c.domain 2) :
    MemLp (c.traceValue w) 2 (dlsBoundaryMeasure c.domain) :=
  c.memLp_boundary (Lp.memLp (W1p.halfSpaceTrace (by norm_num) 0 (c.pull w)))

/-- Transfer a sequence of locally integrable normal error bounds in a chart
to convergence in mean over physical balls. -/
theorem mean_of_normal_bounds {u : X → ℝ} {a : Source n → ℝ} {F : ℕ → Source n → ℝ}
    (ha : LocallyIntegrable a volume) (hF : ∀ k, LocallyIntegrable (F k) volume)
    (hf : ∀ᵐ y ∂volume, Tendsto (fun k => F k y) atTop (𝓝 0))
    (hu : AEStronglyMeasurable u (volume.restrict (c.domain : Set X)))
    (hb : ∀ k : ℕ, ∀ᵐ z ∂volume.restrict (U : Set H),
      z.ofLp.1 < 1 / ((k : ℝ)+1) → |u (c.e z) - a z.ofLp.2| ≤ F k z.ofLp.2) :
    HasMeanTrace c.domain (dlsBoundaryMeasure c.domain) u (a ∘ c.project) := by
  have hset : {z : ℝ × Source n | 0 < z.1} = WithLp.toLp 2 ⁻¹' (U : Set H) := by
    ext z
    exact (mem_normalHalfSpace 0 (WithLp.toLp 2 z)).symm
  have hp := (WithLp.volume_preserving_toLp ℝ (Source n)).restrict_preimage
    (U).isOpen.measurableSet
  have he (k : ℕ) : ∀ᵐ z ∂volume.restrict {z : ℝ × Source n | 0 < z.1},
      z.1 < 1 / ((k : ℝ)+1) → |u (c.coords z) - a z.2| ≤ F k z.2 := by
    rw [hset]
    exact hp.quasiMeasurePreserving.ae (hb k)
  have hm : AEStronglyMeasurable (fun z => u (c.coords z))
      (volume.restrict {z : ℝ × Source n | 0 < z.1}) := by
    have hm' := c.mp.restrict_preimage c.domain.isOpen.measurableSet
    rw [← c.preimage_domain] at hm'
    rw [hset]
    exact hu.comp_quasiMeasurePreserving (hm'.comp hp).quasiMeasurePreserving
  apply (c.ae_boundary_iff _).mpr
  filter_upwards [dls_cylinder_differentiation_all ha hF hf hm he] with y hy
  obtain ⟨l,L,hl,hL,hs⟩ := c.region_bounds y
  apply (hy (c.region y) l L hl hL hs).congr'
  filter_upwards with r
  rw [Function.comp_apply,c.project_boundary]
  exact c.region_average (fun x => |u x - a y|) y r

/-- The flat trace in the chart is the physical boundary value in mean. -/
theorem traceValue_mean (w : W1p volume c.domain 2) :
    HasMeanTrace c.domain (dlsBoundaryMeasure c.domain) (W1p.valueL w) (c.traceValue w) := by
  obtain ⟨F,hF,hb⟩ := dls_flat_slices (c.pull w)
  refine c.mean_of_normal_bounds (a := W1p.halfSpaceTrace (by norm_num) 0 (c.pull w))
    (F := fun k x => Real.sqrt (1/((k : ℝ)+1)) * |F x|)
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    (fun _ => (hF.abs.const_mul _).locallyIntegrable (by norm_num)) ?_
    (Lp.memLp (W1p.valueL w)).aestronglyMeasurable ?_
  · filter_upwards with y
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt.mul_const |F y|
  · intro k
    filter_upwards [hb,c.pull_value w] with z hz hval h
    rw [hval] at hz
    exact hz.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h.le) (abs_nonneg _)))

theorem scalarTraceExists : ScalarTraceExists c.domain :=
  fun w => ⟨c.traceValue w,c.traceValue_memLp w,c.traceValue_mean w⟩


/-- In the chart, zero mean trace implies approximation by compactly
supported smooth functions. The chart domain need not be bounded. -/
theorem zero_mem (w : W1p volume c.domain 2)
    (hz : HasMeanTrace c.domain (dlsBoundaryMeasure c.domain) (W1p.valueL w) 0) :
    w ∈ w1p0Submodule volume c.domain 2 := by
  have hzero : (c.traceValue w) =ᵐ[dlsBoundaryMeasure c.domain] 0 := by
    filter_upwards [c.traceValue_mean w,hz,dls_ae_frontier c.domain] with y hy hy' hfr
    have hi (r : ℝ) (_ : 0 < r) :
        IntegrableOn (W1p.valueL w) (ball y r ∩ (c.domain : Set X)) := by
      rw [IntegrableOn,← Measure.restrict_restrict isOpen_ball.measurableSet]
      exact ((Lp.memLp (W1p.valueL w)).locallyIntegrable (by norm_num)
        |>.integrableOn_isCompact (isCompact_closedBall y r)).mono_set ball_subset_closedBall
    have := dlsInteriorDensity_neBot hfr
    exact tendsto_nhds_unique (dlsInteriorDensity_tendsto_local hi hy)
      (dlsInteriorDensity_tendsto_local hi hy')
  rw [← c.pull_mem_iff w,W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero (by norm_num)]
  apply Lp.ext
  have hh := (c.ae_boundary_iff _).mp hzero
  filter_upwards [hh,Lp.coeFn_zero ℝ 2 (volume : Measure (Source n))] with y hy h0
  rw [h0]
  simpa only [traceValue,Function.comp_apply,project_boundary,Pi.zero_apply] using hy

end LeanGeometry.QValued.DLSTraceChart
