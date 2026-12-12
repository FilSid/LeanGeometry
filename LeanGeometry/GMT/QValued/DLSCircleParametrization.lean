module

public import LeanGeometry.GMT.QValued.DLSCircleAngles
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Sobolev regularity after joining the cyclic sheets

Reparametrize each of the Q consecutive sectors of the angular interval
by [0, 2π]. The sum of the rescaled absolute derivatives of the control
is in Lᵖ for every 1 ≤ p ≤ ∞. Its primitive controls the whole curve.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Topology
open scoped ENNReal
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))

variable {E : Type*} [NormedAddCommGroup E] {Q : ℕ} {p : ℝ≥0∞}

private def density (V : ℝ → ℝ) : ℝ → ℝ :=
  (𝓘).indicator (fun x => ‖deriv V x‖)

private def piece (V : ℝ → ℝ) (i : Fin Q) (t : ℝ) : ℝ :=
  Q * density V (Q * t - 𝓛 * i.val)

private theorem piece_nonneg (V : ℝ → ℝ) (i : Fin Q) (t : ℝ) : 0 ≤ piece V i t := by
  unfold piece density
  apply mul_nonneg (Nat.cast_nonneg _)
  exact indicator_nonneg (fun _ _ => norm_nonneg _) _

private theorem piece_memLp {V : ℝ → ℝ} (hV : MemLp (deriv V) p (volume.restrict 𝓘))
    (i : Fin Q) : MemLp (piece V i) p volume := by
  have hQ : (Q:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have hm : MemLp (density V) p volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hV.norm
  have hsub := hm.comp_measurePreserving (measurePreserving_sub_right volume (𝓛 * i.val))
  have hmul : MemLp (density V ∘ (fun t => t - 𝓛 * i.val)) p
      (volume.map (fun t : ℝ => Q * t)) := by
    rw [Real.map_volume_mul_left hQ]
    exact hsub.smul_measure ENNReal.ofReal_ne_top
  exact (hmul.comp_of_map (by fun_prop)).const_mul (Q : ℝ)

private theorem sector_integral (V : ℝ → ℝ) (i : Fin Q) (s t : ℝ) :
    (∫ x in dlsRootAngle i s..dlsRootAngle i t, piece V i x) =
      ∫ x in s..t, density V x := by
  have hQ : (Q:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  unfold piece dlsRootAngle
  rw [intervalIntegral.integral_const_mul,← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left (fun y => density V (y - 𝓛 * i.val)),
    intervalIntegral.integral_comp_sub_right,mul_div_cancel₀ _ hQ,mul_div_cancel₀ _ hQ,
    add_sub_cancel_right,add_sub_cancel_right]

private theorem sector_bound (hp : 1 ≤ p) {V : ℝ → ℝ}
    (hV : AbsolutelyContinuousOnInterval V 0 𝓛)
    (hd : MemLp (deriv V) p (volume.restrict 𝓘))
    (i : Fin Q) {s t : ℝ} (hs : s ∈ 𝓘) (ht : t ∈ 𝓘) (hst : s ≤ t) :
    V t - V s ≤ ∫ x in dlsRootAngle i s..dlsRootAngle i t, ∑ j : Fin Q, piece V j x := by
  have hst' := (dlsRootAngle_strictMono i).monotone hst
  have int {g : ℝ → ℝ} (hg : MemLp g p volume) :
      IntervalIntegrable g volume (dlsRootAngle i s) (dlsRootAngle i t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst').mpr ((hg.restrict _).integrable hp)
  apply le_trans _ (intervalIntegral.integral_mono_on hst' (int (piece_memLp hd i))
    (int (memLp_finsetSum Finset.univ (fun j _ => piece_memLp hd j)))
    (fun x _ => Finset.single_le_sum (fun j _ => piece_nonneg V j x) (Finset.mem_univ i)))
  have hsub : uIcc s t ⊆ 𝓘 := by
    rw [uIcc_of_le hst]
    exact Icc_subset_Icc hs.1 ht.2
  have hac := hV.mono (show uIcc s t ⊆ uIcc 0 𝓛 by
    rw [uIcc_of_le (by positivity : 0 ≤ 𝓛)]; exact hsub)
  rw [sector_integral,← hac.integral_deriv_eq_sub]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_integral_norm hst).trans_eq
    (intervalIntegral.integral_congr (fun _ hx => (indicator_of_mem (hsub hx) (fun t => ‖deriv V t‖)).symm))

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem sobolev_of_integral {h : ℝ → E} {D : ℝ → ℝ}
    (hi : MemLp D p (volume.restrict 𝓘)) (hp : 1 ≤ p)
    (hh : ∀ x ∈ 𝓘, ∀ y ∈ 𝓘, x ≤ y → dist (h x) (h y) ≤ ∫ t in x..y, D t) :
    AbsolutelyContinuousOnInterval h 0 𝓛 ∧ MemLp (deriv h) p (volume.restrict 𝓘) := by
  have hL : 0 ≤ 𝓛 := by positivity
  have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le hL).mpr (hi.integrable hp)
  let W (x : ℝ) := ∫ t in (0:ℝ)..x, D t
  have hab : AbsolutelyContinuousOnInterval W 0 𝓛 :=
    hI.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hsub {x : ℝ} (hx : x ∈ 𝓘) :=
    hI.mono_set (uIcc_subset_uIcc left_mem_uIcc (show x ∈ uIcc 0 𝓛 from uIcc_of_le hL ▸ hx))
  have hbound (x) (hx : x ∈ 𝓘) (y) (hy : y ∈ 𝓘) :
      dist (h x) (h y) ≤ dist (W x) (W y) := by
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm,dist_comm (W x)]
      exact this y hy x hx (le_of_not_ge hxy)
    unfold W
    rw [Real.dist_eq,abs_sub_comm,intervalIntegral.integral_interval_sub_left (hsub hy) (hsub hx)]
    exact (hh x hx y hy hxy).trans (le_abs_self _)
  constructor
  · rw [absolutelyContinuousOnInterval_iff] at hab ⊢
    intro ε hε
    obtain ⟨δ,hδ,hδ'⟩ := hab ε hε
    refine ⟨δ,hδ,fun P hP hlen => (Finset.sum_le_sum (fun i hi => ?_)).trans_lt (hδ' _ hP hlen)⟩
    obtain ⟨hx,hy⟩ := hP.1 i hi
    rw [uIcc_of_le hL] at hx hy
    exact hbound _ hx _ hy
  apply hi.mono (aestronglyMeasurable_deriv _ _)
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hI.ae_hasDerivAt_integral]
    with x hx hder
  by_cases hd : DifferentiableAt ℝ h x
  · have hw : HasDerivAt W (D x) x :=
      hder (uIcc_of_le hL ▸ Ioo_subset_Icc_self hx) 0 left_mem_uIcc
    apply le_of_tendsto_of_tendsto hd.hasDerivAt.tendsto_slope.norm hw.tendsto_slope.norm
    have hn : 𝓘 ∈ 𝓝[≠] x := mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
    filter_upwards [hn] with y hy
    simp only [slope_def_module,norm_smul,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hbound y hy x (Ioo_subset_Icc_self hx)) (norm_nonneg _)
  · rw [deriv_zero_of_not_differentiableAt hd,norm_zero]
    exact norm_nonneg _

/-- A single curve on the cut interval assembled from a cyclic Sobolev
selection is itself Sobolev, with no integrability loss at the joins. -/
theorem IsCircleSelection.parametrization {f : ℝ → Sym E Q} {u : ℝ → Fin Q → E}
    (hu : IsCircleSelection p f u) (hQ : 0 < Q) (hp : 1 ≤ p) {h : ℝ → E}
    (he : ∀ i t, t ∈ 𝓘 → h (dlsRootAngle i t) = u t i) :
    AbsolutelyContinuousOnInterval h 0 𝓛 ∧ MemLp (deriv h) p (volume.restrict 𝓘) := by
  obtain ⟨_,V,hV,hd,hv⟩ := hu
  let B (x : ℝ) := ∑ i : Fin Q, piece V i x
  have hB : MemLp B p (volume.restrict 𝓘) :=
    (memLp_finsetSum Finset.univ (fun i _ => piece_memLp hd i)).restrict _
  let W (x : ℝ) := ∫ t in (0:ℝ)..x, B t
  have hL : 0 ≤ 𝓛 := by positivity
  have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le hL).mpr (hB.integrable hp)
  have hsub {x : ℝ} (hx : x ∈ 𝓘) :=
    hI.mono_set (uIcc_subset_uIcc left_mem_uIcc (show x ∈ uIcc 0 𝓛 from uIcc_of_le hL ▸ hx))
  have hw {x y : ℝ} (hx : x ∈ 𝓘) (hy : y ∈ 𝓘) : W y - W x = ∫ t in x..y, B t :=
    intervalIntegral.integral_interval_sub_left (hsub hy) (hsub hx)
  refine sobolev_of_integral hB hp (fun x hx y hy hxy => ?_)
  rw [← hw hx hy]
  refine dls_glue_sectors hQ h W ?_ x hx y hy hxy
  intro i s hs t ht hst
  rw [he i s hs,he i t ht,hw (dlsRootAngle_mem i hs) (dlsRootAngle_mem i ht)]
  exact (hv s hs t ht hst i).trans (sector_bound hp hV hd i hs ht hst)

end LeanGeometry.QValued
