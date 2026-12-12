module

public import LeanGeometry.GMT.QValued.DLSTheorem08

/-! # Scalar trace at infinity

DLS Propositions 2.10 and 4.5. On a bounded domain, exponent infinity
embeds into exponent two. The interior density filter ignores changes
on volume-null sets, so it also preserves the essential supremum bound.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory TopologicalSpace Metric Bornology Filter TauCeti Set
open scoped ENNReal Topology

variable {m n : ℕ}

/-- A volume-a.e. condition on the domain holds along the interior
density filter at every boundary point. -/
theorem dlsInteriorDensity_le_ae (Ω : Opens (Source m)) (y : Source m) :
    dlsInteriorDensity Ω y ≤ ae (volume.restrict (Ω : Set (Source m))) := by
  classical
  intro s hs
  let w : Source m → ℝ := fun x => if x ∈ s then 0 else 1
  have hw (r : ℝ) : w =ᵐ[volume.restrict (ball y r ∩ (Ω : Set (Source m)))] (fun _ => 0) := by
    have he : ∀ᵐ x ∂volume.restrict (Ω : Set (Source m)), x ∈ s := hs
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right he] with x hx
    exact ite_eq_left hx
  refine ⟨w,fun x _ => by unfold w; split <;> norm_num,fun r _ => ?_,?_,fun x _ hx => ?_⟩
  · exact (show IntegrableOn (fun _ => (0 : ℝ)) (ball y r ∩ (Ω : Set (Source m))) from
      integrableOn_zero).congr_fun_ae (hw r).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards with r
    simpa only [average_zero] using (average_congr (hw r)).symm
  · by_contra hn
    simp [w,hn] at hx

/-- Lower the Sobolev exponent on a bounded domain without changing
either the value or the weak gradient. -/
theorem dls_lower_w1p {Ω : Opens (Source m)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hb : IsBounded (Ω : Set (Source m))) (hpq : p ≤ q) (w : W1p volume Ω q) :
    ∃ v : W1p volume Ω p,
      (W1p.valueL v : Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))] W1p.valueL w ∧
      (W1p.gradient v : Source m → Source m) =ᵐ[volume.restrict (Ω : Set (Source m))]
        W1p.gradient w := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Source m))) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hu := (Lp.memLp (W1p.value w)).mono_exponent hpq
  have hg := (Lp.memLp (W1p.gradient w)).mono_exponent hpq
  have hd : HasWeakFDerivOn volume Ω (hu.toLp _) (fun x => innerSL ℝ (hg.toLp _ x)) := by
    apply ((W1p.hasWeakFDerivOn w).congr_ae hu.coeFn_toLp.symm).congr_ae_deriv
    filter_upwards [hg.coeFn_toLp] with x hx using congrArg (innerSL ℝ) hx.symm
  refine ⟨W1p.mk _ _ hd,?_⟩
  rw [W1p.valueL_apply,W1p.valueL_apply,W1p.value_mk,W1p.gradient_mk]
  exact ⟨hu.coeFn_toLp,hg.coeFn_toLp⟩

/-- Boundary restriction preserves the essential supremum bound. -/
theorem dls_mean_trace_essSup {Ω : Opens (Source (n+1))}
    (hb : IsBounded (Ω : Set (Source (n+1)))) {w : W1p volume Ω ∞} {a : Source (n+1) → ℝ}
    (hu : HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) a) :
    ∀ᵐ y ∂dlsBoundaryMeasure Ω, ‖a y‖ ≤ ‖W1p.valueL w‖ := by
  let μ := volume.restrict (Ω : Set (Source (n+1)))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let u : Source (n+1) → ℝ := W1p.valueL w
  have hm : MemLp u ∞ μ := Lp.memLp _
  have hfin : eLpNormEssSup u μ ≠ ∞ :=
    (eLpNorm_exponent_top hm.aestronglyMeasurable).symm.trans_ne hm.eLpNorm_ne_top
  have he : ∀ᵐ x ∂μ, ‖u x‖ ≤ (eLpNormEssSup u μ).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := u)] with x hx
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hfin hx
  rw [Lp.norm_def,eLpNorm_exponent_top hm.aestronglyMeasurable]
  filter_upwards [hu,dls_ae_frontier Ω] with y hy hfront
  have := dlsInteriorDensity_neBot hfront
  exact le_of_tendsto (dlsInteriorDensity_tendsto (hm.integrable (by simp)) hy).norm
    (he.filter_mono (dlsInteriorDensity_le_ae _ _))

/-- The trace of an essentially bounded Sobolev function is essentially
bounded by the same constant. -/
theorem IsDLSLipschitzDomain.scalar_trace_top {Ω : Opens (Source (n+1))}
    (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set (Source (n+1))))
    (w : W1p volume Ω ∞) :
    ∃ a : Source (n+1) → ℝ, MemLp a ∞ (dlsBoundaryMeasure Ω) ∧
      HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) a := by
  obtain ⟨v,hv,_⟩ := dls_lower_w1p hb (p := 2) le_top w
  obtain ⟨a,ha,ht⟩ := h.scalarTraceExists hb v
  have hu := ht.congr hv EventuallyEq.rfl
  refine ⟨a,?_,hu⟩
  exact memLp_top_of_bound ha.aestronglyMeasurable _ (dls_mean_trace_essSup hb hu)

/-- Automatic boundedness at all exponents, including infinity. -/
theorem dls_scalar_trace_bound_all {Ω : Opens (Source (n+1))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hb : IsBounded (Ω : Set (Source (n+1)))) (hex : ScalarTraceExistsAt Ω p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : W1p volume Ω p) (a : Lp ℝ p (dlsBoundaryMeasure Ω)),
      HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) a → ‖a‖ ≤ C * ‖w‖ := by
  by_cases hp : p = ∞
  · subst p
    refine ⟨1,zero_le_one,fun w a ha => ?_⟩
    rw [one_mul,Lp.norm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable a)]
    have he := eLpNormEssSup_le_of_ae_bound (dls_mean_trace_essSup hb ha)
    apply (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne he).trans
    rw [ENNReal.toReal_ofReal (norm_nonneg _),W1p.valueL_apply]
    exact W1p.norm_value_le w
  exact dls_scalar_trace_bound_finite hp hb hex

end LeanGeometry.QValued
