module

public import LeanGeometry.GMT.QValued.DLSCircleIrreducible

/-! # Intrinsic Dirichlet energy on the unit circle

DLS, Definition 0.6 and Lemma 3.12. On the unit circle angular speed
is arclength speed. We use the least weak bound on the cut interval.
Any a.e. differentiable selection gives the same density, including at
collisions. This permits computing the energy using root angles.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Topology
open scoped ENNReal
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))

variable {E : Type*} [NormedAddCommGroup E] {Q : ℕ} {f : ℝ → Sym E Q}

/-- Definition 0.6 on the circle using the angular coordinate. -/
@[expose] def HasCircleEnergy (f : ℝ → Sym E Q) (D : ℝ) : Prop :=
  IsCircleSobolev 2 f ∧ ∃ B, IsLeastIntervalSobolevBound 0 𝓛 2 f B ∧
    D = ∫ t in 𝓘, B t ^ 2

theorem HasCircleEnergy.unique {D D' : ℝ} (h : HasCircleEnergy f D)
    (h' : HasCircleEnergy f D') : D = D' := by
  obtain ⟨_,B,hB,rfl⟩ := h
  obtain ⟨_,B',hB',rfl⟩ := h'
  exact integral_congr_ae ((hB.ae_eq hB').mono fun _ he => congrArg (· ^ 2) he)

theorem HasCircleEnergy.nonneg {D : ℝ} (h : HasCircleEnergy f D) : 0 ≤ D := by
  obtain ⟨_,B,_,rfl⟩ := h
  exact integral_nonneg fun _ => sq_nonneg _

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCircleSobolev.energy (hf : IsCircleSobolev 2 f) : ∃ D, HasCircleEnergy f D := by
  obtain ⟨_,hb⟩ := hf.2.2.2
  obtain ⟨_,_,_,_,_,hl⟩ := dls_interval_least_derivative (by positivity) hf.1 hb
  exact ⟨_,hf,_,hl,rfl⟩

/-- Sheetwise energy for an arbitrary selection. Only a.e. differentiability
is needed here, since Sobolev membership is known separately. -/
theorem IsCircleSobolev.energy_of_selection (hf : IsCircleSobolev 2 f)
    {u v : ℝ → Fin Q → E}
    (hu : ∀ t ∈ 𝓘, (List.ofFn (u t) : Multiset E) = (f t).val)
    (hv : ∀ᵐ t ∂volume.restrict 𝓘, ∀ i, HasDerivAt (fun x => u x i) (v t i) t) :
    HasCircleEnergy f (∫ t in 𝓘, ∑ i, ‖v t i‖^2) := by
  have hL : 0 < 𝓛 := by positivity
  obtain ⟨_,hb⟩ := hf.2.2.2
  obtain ⟨F,g,he,hg,ha,hl⟩ := dls_interval_least_derivative hL hf.1 hb
  refine ⟨hf,_,hl,integral_congr_ae ?_⟩
  let U (t : ℝ) := forgetLabels (WithLp.toLp 2 (u t))
  have hU : EqOn U f 𝓘 := fun x hx => Sym.ext (hu x hx)
  have hc : ContinuousOn F 𝓘 := by
    have hc' : ContinuousOn g 𝓘 := continuousOn_pi.mpr fun i => by
      simpa only [uIcc_of_le hL.le] using (ha i).1.continuousOn
    exact (forgetLabels_lipschitz.continuous.comp_continuousOn
      ((PiLp.homeomorph 2 (fun _ : Fin Q => E)).symm.continuous.comp_continuousOn hc')).congr
      fun x _ => Sym.ext (hg x).symm
  have hUF : EqOn U F 𝓘 :=
    hU.trans (eqOn_Icc_of_continuousOn_ae_eq hL hf.2.1 hc he)
  have hd (i) := (ha i).1.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have hi : ∀ᵐ t ∂volume.restrict 𝓘, t ∈ Ioo 0 𝓛 := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hv,hi,ae_restrict_of_ae (ae_all_iff.mpr hd)] with t ht hti ht'
  have hti' := Ioo_subset_Icc_self hti
  have huI : t ∈ uIcc 0 𝓛 := uIcc_of_le hL.le ▸ hti'
  have hlim := metric_speed_of_selection (g := u) (f := U) (fun _ => rfl) ht
  have hlim' := metric_speed_of_selection hg (fun i => (ht' i huI).hasDerivAt)
  have hm : 𝓘 ∈ 𝓝[≠] t := mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hti.1 hti.2)
  have hlim'' := hlim.congr' (f₂ := fun y => matchingDist (F y) (F t) / |y-t|) (by
    filter_upwards [hm] with y hy
    rw [hUF hy,hUF hti'])
  have he' := tendsto_nhds_unique hlim'' hlim'
  rw [← he', Real.sq_sqrt (by positivity)]



/-- The speed of a single-valued absolutely continuous path dominates
its endpoint distance in any finite-dimensional real normed space. -/
theorem dls_ac_dist_le_integral {x y : ℝ} (hxy : x ≤ y) {h : ℝ → E}
    (ha : AbsolutelyContinuousOnInterval h x y)
    (hi : IntervalIntegrable (fun t => ‖deriv h t‖) volume x y) :
    dist (h x) (h y) ≤ ∫ t in x..y, ‖deriv h t‖ := by
  let g (t : ℝ) := dist (h t) (h x)
  have hg : AbsolutelyContinuousOnInterval g x y :=
    (LipschitzWith.dist_left (h x)).comp_absolutelyContinuousOnInterval ha
  have he : dist (h x) (h y) = ∫ t in x..y, deriv g t := by
    rw [hg.integral_deriv_eq_sub]
    simp [g,dist_comm (h x)]
  rw [he, intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hxy]
  refine integral_mono_ae (hg.intervalIntegrable_deriv.1) hi.1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hg.ae_differentiableAt,
    ae_restrict_of_ae ha.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hgt hht
  have ht' : t ∈ uIcc x y := uIcc_of_le hxy ▸ Ioc_subset_Icc_self ht
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply le_of_tendsto_of_tendsto (hgt ht').hasDerivAt.tendsto_slope.norm
    (hht ht').hasDerivAt.tendsto_slope.norm
  filter_upwards with z
  simp only [slope_def_module,norm_smul,← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (dist_dist_dist_le_left (h z) (h t) (h x)) (norm_nonneg _)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A common integrable upper gradient gives the additive control used
by a circle selection. -/
theorem isCircleSelection_of_integral {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : ℝ → Fin Q → E} {B : ℝ → ℝ}
    (hu : ∀ t ∈ 𝓘, (List.ofFn (u t) : Multiset E) = (f t).val)
    (hb : MemLp B p (volume.restrict 𝓘))
    (hd : ∀ x ∈ 𝓘, ∀ y ∈ 𝓘, x ≤ y → ∀ i, dist (u x i) (u y i) ≤ ∫ t in x..y, B t) :
    IsCircleSelection p f u := by
  have hL : 0 ≤ 𝓛 := by positivity
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hL).mpr (hb.integrable hp)
  let V (x : ℝ) := ∫ t in (0 : ℝ)..x, B t
  have hV : AbsolutelyContinuousOnInterval V 0 𝓛 :=
    hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hVd : MemLp (deriv V) p (volume.restrict 𝓘) := by
    refine hb.ae_eq ?_
    filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Icc] with x hd hx
    exact (hd (uIcc_of_le hL ▸ hx) 0 left_mem_uIcc).deriv.symm
  refine ⟨hu,V,hV,hVd,fun x hx y hy hxy i => ?_⟩
  exact (hd x hx y hy hxy i).trans_eq (intervalIntegral.integral_interval_sub_left
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hL ▸ hy)))
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hL ▸ hx)))).symm

end LeanGeometry.QValued
