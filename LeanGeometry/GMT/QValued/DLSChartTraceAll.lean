module

public import LeanGeometry.GMT.QValued.DLSChartMean
public import LeanGeometry.GMT.QValued.DLSSobolevTrace
import LeanGeometry.GMT.QValued.DLSEmbedExtension
import LeanGeometry.GMT.QValued.DLSTraceGluing
import LeanGeometry.GMT.QValued.DLSTraceLocalMean
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! # Transfer of normal slice estimates to boundary traces

The chart pullback, cutoff transfer, and patching of mean traces
work with the original exponent throughout. This preserves the
boundary Lᵖ integrability, including p = 1.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory TopologicalSpace Metric Filter TauCeti Set
open scoped ENNReal Topology
variable {n : ℕ} {Ω : Opens (Source (n+1))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
local notation "X" => Source (n+1)
local notation "H" => WithLp 2 (ℝ × Source n)
local notation "U" => normalHalfSpace (E := Source n) 0

/-- Pullback to the flat half-space, with the same Sobolev exponent. -/
def DLSTraceChart.pullAll (c : DLSTraceChart n) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    W1p volume c.domain p →L[ℝ] W1p volume U p :=
  W1p.compMeasurePreservingL (M := c.K) c.mp c.preimage_domain
    c.lip.locallyLipschitz.locallyLipschitzOn
    (fun _ _ => norm_fderiv_le_of_lipschitz ℝ c.lip)

theorem DLSTraceChart.pullAll_value (c : DLSTraceChart n) (w : W1p volume c.domain p) :
    (W1p.valueL (c.pullAll p w) : H → ℝ) =ᵐ[volume.restrict (U : Set H)]
      fun x => W1p.valueL w (c.e x) := by
  simp only [W1p.valueL_apply,DLSTraceChart.pullAll]
  exact W1p.value_compMeasurePreservingL_ae _ _ _ _ w

/-- The normal modulus gives the physical mean trace on one chart. -/
theorem DLSTraceChart.trace_of_slices (c : DLSTraceChart n) (w : W1p volume c.domain p)
    {a : Source n → ℝ} {F : ℕ → Source n → ℝ} (ha : MemLp a p volume)
    (hF : ∀ k, LocallyIntegrable (F k) volume)
    (hf : ∀ᵐ y ∂volume, Tendsto (fun k => F k y) atTop (𝓝 0))
    (he : ∀ k : ℕ, ∀ᵐ z ∂volume.restrict (U : Set H),
      z.ofLp.1 < 1 / ((k : ℝ)+1) →
      |W1p.valueL (c.pullAll p w) z - a z.ofLp.2| ≤ F k z.ofLp.2) :
    MemLp (a ∘ c.project) p (dlsBoundaryMeasure c.domain) ∧
    HasMeanTrace c.domain (dlsBoundaryMeasure c.domain) (W1p.valueL w) (a ∘ c.project) := by
  constructor
  · rw [c.memLp_boundary_iff]
    simpa only [Function.comp_def,c.project_boundary] using ha
  refine c.mean_of_normal_bounds (ha.locallyIntegrable Fact.out) hF hf
    (Lp.memLp _).aestronglyMeasurable (fun k => ?_)
  filter_upwards [he k,c.pullAll_value w] with z hz hval
  rwa [hval] at hz

set_option maxHeartbeats 550000 in
/-- Transfer local scalar trace statements from the model domains to a
bounded open set covered by Lipschitz boundary charts. -/
theorem HasDLSBoundaryCharts.glue_trace (h : HasDLSBoundaryCharts Ω)
    (hb : Bornology.IsBounded (Ω : Set X))
    (hl : ∀ (c : DLSTraceChart n) (v : W1p volume c.domain p),
      ∃ a : X → ℝ, MemLp a p (dlsBoundaryMeasure c.domain) ∧
        HasMeanTrace c.domain (dlsBoundaryMeasure c.domain) (W1p.valueL v) a)
    (w : W1p volume Ω p) :
    ∃ a : X → ℝ, MemLp a p (dlsBoundaryMeasure Ω) ∧
      HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) a := by
  apply dls_glue_mean_traces hb w
  intro y hy
  obtain ⟨c,s,hs,hys,he⟩ := h y hy
  obtain ⟨ψ,hψ,_,hone,hc,ht⟩ := isCompact_singleton.exists_contDiff_cutoff hs
    (singleton_subset_iff.mpr hys)
  obtain ⟨L,hv⟩ := dls_cutoff_transfer_all (p := p) (Ω := Ω) (V := c.domain)
    (fun x hx => he x (ht hx)) hψ hc
  obtain ⟨a,ha,hmean⟩ := hl c (L w)
  let t := s ∩ interior (ψ ⁻¹' {1})
  have ho : IsOpen t := hs.inter isOpen_interior
  have htv : (W1p.valueL (L w) : X → ℝ) =ᵐ[volume.restrict (t ∩ (c.domain : Set X))]
      (W1p.valueL w : X → ℝ) := by
    filter_upwards [ae_restrict_mem (ho.inter c.domain.isOpen).measurableSet,
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hv w)] with x hx hval
    have h1 : ψ x = 1 := (show x ∈ ψ ⁻¹' ({1} : Set ℝ) from interior_subset hx.1.2)
    rw [hval,h1,one_mul]
  exact ⟨t,a,ho,⟨hys,hone (mem_singleton y)⟩,
    dls_local_mean_of_cutoff (p := p) (w := w) (v := L w) ho (fun x hx => he x hx.1) htv ha hmean⟩

end LeanGeometry.QValued
