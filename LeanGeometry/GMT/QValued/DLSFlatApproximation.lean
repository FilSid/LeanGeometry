module

public import LeanGeometry.GMT.QValued.DLSFlatFundamental
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Traces of full-space Sobolev functions

Approximation gives almost-everywhere convergence in the ambient space.
Convergence in L¹ on almost every normal segment gives convergence of
the trace and the fundamental estimate on the whole unit-height strip.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Set Topology TauCeti TopologicalSpace
open scoped Distributions ENNReal Gradient

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
local notation "H" => WithLp 2 (ℝ × E)
local notation "U" => normalHalfSpace (E := E) 0
local notation "I" => Ioc (0 : ℝ) 1
local notation "Test" => 𝓓((⊤ : Opens H), ℝ)

private lemma component_approx {G : Type*} [NormedAddCommGroup G] (hp : p ≠ ∞)
    {u : ℕ → Lp G p (volume.restrict (⊤ : Opens H))} {v : Lp G p (volume.restrict (⊤ : Opens H))}
    (ht : Tendsto u atTop (𝓝 v)) {f : ℕ → H → G} (hf : ∀ k, (u k : H → G) =ᵐ[volume] f k) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ y ∂volume,
      Tendsto (fun k => dlsFlatAverage (f (σ k) - (v : H → G)) y) atTop (𝓝 0) := by
  have hlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp ht
  have hi (k : ℕ) := (Lp.memLp (u k)).sub (Lp.memLp v)
  simp only [Opens.coe_top,Measure.restrict_univ] at hlim hi
  have he (k : ℕ) : ((u k : H → G) - v) =ᵐ[volume] f k - (v : H → G) :=
    (hf k).sub (EventuallyEq.rfl)
  apply dls_flat_average_subseq hp (fun k => (hi k).ae_eq (he k))
  exact hlim.congr' (.of_forall fun k => eLpNorm_congr_ae (he k))

private theorem approximate_jet (hp : p ≠ ∞) (w : W1p volume (⊤ : Opens H) p) :
    ∃ φ : ℕ → Test, (∀ᵐ z ∂volume, Tendsto (fun k => φ k z) atTop (𝓝 (W1p.value w z))) ∧
      ∀ᵐ y ∂volume,
        Tendsto (fun k => dlsFlatAverage ((φ k : H → ℝ) - (W1p.value w : H → ℝ)) y) atTop (𝓝 0) ∧
        Tendsto (fun k => dlsFlatAverage (∇ (φ k : H → ℝ) - (W1p.gradient w : H → H)) y) atTop (𝓝 0) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (W1p.denseRange_ofTestFunctionₗ_top hp w)
  choose ψ hψ using hu
  have hv := (W1p.valueL.continuous.tendsto w).comp ht
  have hg := (W1p.gradientL.continuous.tendsto w).comp ht
  simp only [Function.comp_def,W1p.valueL_apply,W1p.gradientL_apply] at hv hg
  have hv' (k : ℕ) : (W1p.value (u k) : H → ℝ) =ᵐ[volume] ψ k := by
    rw [← hψ k,W1p.value_ofTestFunctionₗ]
    have h := testFunctionLp_apply_ae (mu := volume) p (ψ k)
    simp only [Opens.coe_top,Measure.restrict_univ] at h
    exact h
  have hg' (k : ℕ) : (W1p.gradient (u k) : H → H) =ᵐ[volume] ∇ (ψ k : H → ℝ) := by
    rw [← hψ k,W1p.gradient_ofTestFunctionₗ]
    have h := gradientTestFunctionLp_apply_ae (mu := volume) p (ψ k)
    simp only [Opens.coe_top,Measure.restrict_univ] at h
    exact h
  obtain ⟨σ,hσ,hval⟩ := component_approx hp hv hv'
  obtain ⟨τ,hτ,hgrad⟩ := component_approx hp (hg.comp hσ.tendsto_atTop)
    (f := fun k => ∇ (ψ (σ k) : H → ℝ)) (fun k => hg' (σ k))
  obtain ⟨ρ,hρ,hpt⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hv.comp (hσ.comp hτ).tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨fun k => ψ (σ (τ (ρ k))),?_,?_⟩
  · simp only [Opens.coe_top,Measure.restrict_univ,Function.comp_apply] at hpt
    filter_upwards [hpt,ae_all_iff.mpr hv'] with z hz he
    exact hz.congr' (.of_forall fun k => he (σ (τ (ρ k))))
  · filter_upwards [hval,hgrad] with y hy hz
    exact ⟨hy.comp (hτ.comp hρ).tendsto_atTop,hz.comp hρ.tendsto_atTop⟩

/-- Full-space trace estimate with the actual integral of the gradient
along the segment, valid simultaneously at almost every point in the strip. -/
theorem dls_flat_trace_ambient (hp : p ≠ ∞) (w : W1p volume (⊤ : Opens H) p) :
    let a := dlsFlatTraceValue (W1p.value w) (W1p.gradient w)
    MemLp a p volume ∧ (eLpNorm a p volume).toReal ≤ 2 * ‖w‖ ∧
    ∀ᵐ z : H ∂volume, z.ofLp.1 ∈ I →
      |W1p.value w z - a z.ofLp.2| ≤
        ∫ s in Ioc 0 z.ofLp.1, ‖W1p.gradient w (WithLp.toLp 2 (s,z.ofLp.2))‖ := by
  let a := dlsFlatTraceValue (W1p.value w) (W1p.gradient w)
  obtain ⟨φ,hφ,he⟩ := approximate_jet hp w
  have hu := Lp.memLp (W1p.value w)
  have hg := Lp.memLp (W1p.gradient w)
  simp only [Opens.coe_top,Measure.restrict_univ] at hu hg
  have hi := dls_slice_integrable hp hu
  have hj := dls_slice_integrable hp hg
  have ha : ∀ᵐ y ∂volume, Tendsto (fun k => φ k (WithLp.toLp 2 (0,y))) atTop (𝓝 (a y)) := by
    filter_upwards [hi,hj,he] with y hy hz he'
    have h := he'.1.add he'.2
    rw [zero_add] at h
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ h
    filter_upwards with k
    rw [dist_eq_norm]
    exact dls_flat_test_error (φ k) _ _ y hy hz
  have hm : AEStronglyMeasurable a volume := by
    have hcont (k : ℕ) : Continuous (fun y : E => φ k (WithLp.toLp 2 (0,y))) :=
      (φ k).contDiff.continuous.comp
        ((WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp (continuous_const.prodMk continuous_id))
    exact (aemeasurable_of_tendsto_metrizable_ae' (fun k => (hcont k).aemeasurable) ha).aestronglyMeasurable
  have hb : eLpNorm a p volume ≤ eLpNorm (W1p.value w : H → ℝ) p volume +
      eLpNorm (W1p.gradient w : H → H) p volume := by
    apply le_trans _ (add_le_add (dls_flat_average_le hp hu) (dls_flat_average_le hp hg))
    apply le_trans _ (eLpNorm_add_le Fact.out)
    apply eLpNorm_mono_ae hm
    filter_upwards [hi,hj] with y hy hz
    rw [Pi.add_apply,Real.norm_eq_abs (dlsFlatAverage _ y + _)]
    exact (dls_flat_value_bound _ _ y hy hz).trans (le_abs_self _)
  have ht := ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top,hg.eLpNorm_ne_top⟩
  refine ⟨hb.trans_lt (lt_top_iff_ne_top.mpr ht),?_,?_⟩
  · have h := ENNReal.toReal_mono ht hb
    rw [ENNReal.toReal_add hu.eLpNorm_ne_top hg.eLpNorm_ne_top] at h
    have h' := add_le_add (W1p.norm_value_le w) (W1p.norm_gradient_le w)
    rw [Lp.norm_def,Lp.norm_def,← two_mul] at h'
    simp only [Opens.coe_top,Measure.restrict_univ] at h'
    exact h.trans h'
  · have hline : ∀ᵐ z : ℝ × E ∂volume,
        Tendsto (fun k => φ k (WithLp.toLp 2 (0,z.2))) atTop (𝓝 (a z.2)) ∧
        IntegrableOn (fun t => W1p.gradient w (WithLp.toLp 2 (t,z.2))) I volume ∧
        Tendsto (fun k => dlsFlatAverage (∇ (φ k : H → ℝ) - (W1p.gradient w : H → H))
          z.2) atTop (𝓝 0) :=
      Measure.quasiMeasurePreserving_snd.ae (ha.and (hj.and (he.mono fun _ hx => hx.2)))
    filter_upwards [hφ,(WithLp.volume_preserving_ofLp ℝ E).quasiMeasurePreserving.ae hline]
      with z hz hzt
    intro hz'
    obtain ⟨h₁,h₂,h₃⟩ := hzt
    have hsum := h₃.const_add
      (∫ s in Ioc 0 z.ofLp.1, ‖W1p.gradient w (WithLp.toLp 2 (s,z.ofLp.2))‖)
    rw [add_zero] at hsum
    apply le_of_tendsto_of_tendsto (hz.sub h₁).abs hsum
    exact .of_forall fun k => dls_flat_test_vertical (φ k) _ _ h₂ hz'

end LeanGeometry.QValued
