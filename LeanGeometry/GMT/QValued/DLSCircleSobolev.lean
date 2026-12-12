module

public import LeanGeometry.GMT.QValued.DLSIntervalLipschitz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Sobolev loops and control of their labels

For De Lellis–Spadaro, *Q-valued functions revisited*, Definition 1.4
and Proposition 1.5 (pp. 9–10), use the angular coordinate in [0, 2π].
The Sobolev condition is imposed via the weak scalar tests of Definition
0.5 on the cut interval. A common absolutely continuous real control
permits both passage to subfamilies and switching sheets at collisions.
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

/-- Sobolev loop represented by its continuous representative on the cut interval. -/
@[expose] def IsCircleSobolev (p : ℝ≥0∞) (f : ℝ → Sym E Q) : Prop :=
  1 ≤ p ∧ ContinuousOn f 𝓘 ∧ f 𝓛 = f 0 ∧ ∃ B, IsIntervalSobolevBound 0 𝓛 p f B

/-- An additive control for all labels in the selection. -/
@[expose] def IsCircleSelection (p : ℝ≥0∞) (f : ℝ → Sym E Q) (u : ℝ → Fin Q → E) : Prop :=
  (∀ t ∈ 𝓘, (List.ofFn (u t) : Multiset E) = (f t).val) ∧
    ∃ V : ℝ → ℝ, AbsolutelyContinuousOnInterval V 0 𝓛 ∧
      MemLp (deriv V) p (volume.restrict 𝓘) ∧
      ∀ x ∈ 𝓘, ∀ y ∈ 𝓘, x ≤ y → ∀ i, dist (u x i) (u y i) ≤ V y - V x

variable {f : ℝ → Sym E Q} {u : ℝ → Fin Q → E}

theorem IsCircleSobolev.selection [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : IsCircleSobolev p f) : ∃ u, IsCircleSelection p f u := by
  have hL : 0 < 𝓛 := by positivity
  obtain ⟨hp,hc,_,B,hB⟩ := h
  obtain ⟨F,he,hF,_,hf⟩ := hB.exists_representative hL hp
  have hh := eqOn_Icc_of_continuousOn_ae_eq hL hc hF he
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr (hB.1.integrable hp)
  let V (x : ℝ) := ∫ t in (0 : ℝ)..x, B t
  have hV : AbsolutelyContinuousOnInterval V 0 𝓛 :=
    hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hVd : MemLp (deriv V) p (volume.restrict 𝓘) := by
    refine hB.1.ae_eq ?_
    filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Icc] with x hd hx
    exact (hd (uIcc_of_le hL.le ▸ hx) 0 left_mem_uIcc).deriv.symm
  have hv (x y : ℝ) (hx : x ∈ uIcc 0 𝓛) (hy : y ∈ uIcc 0 𝓛) (hxy : x ≤ y) :
      matchingDist (F x) (F y) ≤ V y - V x := by
    unfold V
    rw [intervalIntegral.integral_interval_sub_left
      (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hy))
      (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hx))]
    exact hf x (uIcc_of_le hL.le ▸ hx) y (uIcc_of_le hL.le ▸ hy) hxy
  obtain ⟨u,hu,_,hd⟩ := exists_ac_path_selection F V hV (fun x hx y hy => hv x y hx hy)
  rw [uIcc_of_le hL.le] at hd
  refine ⟨u,fun t ht => by rw [hh ht,hu],V,hV,hVd,fun x hx y hy hxy i => ?_⟩
  exact (PiLp.dist_apply_le (WithLp.toLp 2 (u x)) (WithLp.toLp 2 (u y)) i).trans
    (hd x hx y hy hxy)

private theorem control_abs {Y : Type*} [MetricSpace Y] {V : ℝ → ℝ} {g : ℝ → Y}
    (h : ∀ x ∈ 𝓘, ∀ y ∈ 𝓘, x ≤ y → dist (g x) (g y) ≤ V y - V x)
    {x y : ℝ} (hx : x ∈ 𝓘) (hy : y ∈ 𝓘) :
    dist (g x) (g y) ≤ dist (V x) (V y) := by
  rw [Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm]
    exact (h x hx y hy hxy).trans (le_abs_self _)
  · rw [dist_comm]
    exact (h y hy x hx hyx).trans (le_abs_self _)

private theorem ac_control {Y : Type*} [MetricSpace Y] {V : ℝ → ℝ} {g : ℝ → Y}
    (hV : AbsolutelyContinuousOnInterval V 0 𝓛)
    (h : ∀ x ∈ 𝓘, ∀ y ∈ 𝓘, dist (g x) (g y) ≤ dist (V x) (V y)) :
    AbsolutelyContinuousOnInterval g 0 𝓛 := by
  rw [absolutelyContinuousOnInterval_iff] at hV ⊢
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := hV ε hε
  refine ⟨δ,hδ,fun P hP hlen => (Finset.sum_le_sum (fun i hi => ?_)).trans_lt (hδ' _ hP hlen)⟩
  obtain ⟨hx,hy⟩ := hP.1 i hi
  rw [uIcc_of_le (by positivity : 0 ≤ 𝓛)] at hx hy
  exact h _ hx _ hy

theorem IsCircleSelection.continuousOn (h : IsCircleSelection p f u) (i : Fin Q) :
    ContinuousOn (fun t => u t i) 𝓘 := by
  obtain ⟨_,V,hV,_,hv⟩ := h
  rw [← uIcc_of_le (by positivity : 0 ≤ 𝓛)]
  exact (ac_control hV (fun _ hx _ hy =>
    control_abs (g := fun t => u t i) (fun x hx y hy hxy => hv x hx y hy hxy i) hx hy)).continuousOn

private theorem scalar_control {V g : ℝ → ℝ}
    (hV : AbsolutelyContinuousOnInterval V 0 𝓛) (hd : MemLp (deriv V) p (volume.restrict 𝓘))
    (hg : ∀ x ∈ 𝓘, ∀ y ∈ 𝓘, dist (g x) (g y) ≤ dist (V x) (V y)) :
    MemLp g p (volume.restrict 𝓘) ∧ ∃ d : ℝ → ℝ, MemLp d p (volume.restrict 𝓘) ∧
      HasWeakIntervalDeriv g d 0 𝓛 ∧ ∀ᵐ x ∂volume.restrict 𝓘, |d x| ≤ ‖deriv V x‖ := by
  have hL : 0 ≤ 𝓛 := by positivity
  have ha := ac_control hV hg
  have hder : ∀ᵐ x ∂volume.restrict 𝓘, |deriv g x| ≤ ‖deriv V x‖ := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae ha.ae_differentiableAt,ae_restrict_of_ae hV.ae_differentiableAt]
      with x hx hxg hxV
    have hx' : x ∈ uIcc 0 𝓛 := uIcc_of_le hL ▸ Ioo_subset_Icc_self hx
    have hn : 𝓘 ∈ 𝓝[≠] x := mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
    rw [← Real.norm_eq_abs]
    apply le_of_tendsto_of_tendsto (hxg hx').hasDerivAt.tendsto_slope.norm
      (hxV hx').hasDerivAt.tendsto_slope.norm
    filter_upwards [hn] with y hy
    simp only [slope_fun_def_field,Real.norm_eq_abs,abs_div]
    exact div_le_div_of_nonneg_right (by
      simpa only [Real.dist_eq] using hg y hy x (Ioo_subset_Icc_self hx)) (abs_nonneg _)
  have hgc : ContinuousOn g 𝓘 := uIcc_of_le hL ▸ ha.continuousOn
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hgc.norm
  refine ⟨MemLp.of_bound (hgc.aestronglyMeasurable measurableSet_Icc) M ?_,
    deriv g,hd.mono (measurable_deriv g).aestronglyMeasurable ?_,
    hasWeakIntervalDeriv_of_absolutelyContinuousOnInterval ha,hder⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hM (mem_image_of_mem _ hx)
  · simpa only [Real.norm_eq_abs] using hder


private theorem control_dist {Y : Type*} [MetricSpace Y] {g : ℝ → Y} {V : ℝ → ℝ}
    (hv : ∀ x ∈ 𝓘, ∀ y ∈ 𝓘, dist (g x) (g y) ≤ dist (V x) (V y)) (T : Y) :
    ∀ x ∈ 𝓘, ∀ y ∈ 𝓘, dist (dist (g x) T) (dist (g y) T) ≤ dist (V x) (V y) :=
  fun x hx y hy => (dist_dist_dist_le_left (g x) (g y) T).trans (hv x hx y hy)

private theorem of_control {V : ℝ → ℝ} (hp : 1 ≤ p) (he : f 𝓛 = f 0)
    (hV : AbsolutelyContinuousOnInterval V 0 𝓛) (hd : MemLp (deriv V) p (volume.restrict 𝓘))
    (hv : ∀ x ∈ 𝓘, ∀ y ∈ 𝓘, dist (f x) (f y) ≤ dist (V x) (V y)) :
    IsCircleSobolev p f := by
  have hL : 0 ≤ 𝓛 := by positivity
  refine ⟨hp,?_,he,fun x => ‖deriv V x‖,hd.norm,.of_forall (fun _ => norm_nonneg _),fun T => ?_⟩
  · apply UniformContinuousOn.continuousOn
    rw [Metric.uniformContinuousOn_iff]
    have hu : UniformContinuousOn V 𝓘 := uIcc_of_le hL ▸ hV.uniformContinuousOn
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
    exact ⟨δ,hδ,fun x hx y hy hxy => (hv x hx y hy).trans_lt (hh x hx y hy hxy)⟩
  · have hd' (x) (hx : x ∈ 𝓘) (y) (hy : y ∈ 𝓘) :
        dist (matchingDist (f x) T) (matchingDist (f y) T) ≤ dist (V x) (V y) :=
      control_dist (g := f) hv T x hx y hy
    exact scalar_control (g := fun t => matchingDist (f t) T) hV hd hd'

/-- Recombination of finitely many controlled sheets preserves the Sobolev
condition whenever the unordered endpoints agree. -/
theorem IsCircleSelection.sobolev (h : IsCircleSelection p f u) (hp : 1 ≤ p)
    (he : f 𝓛 = f 0) : IsCircleSobolev p f := by
  obtain ⟨hu,V,hV,hd,hv⟩ := h
  let c : ℝ := Real.sqrt Q
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hdc : MemLp (deriv (fun t => c * V t)) p (volume.restrict 𝓘) := by
    refine (hd.const_mul c).ae_eq ?_
    filter_upwards [ae_restrict_of_ae hV.ae_differentiableAt,
      ae_restrict_mem measurableSet_Icc] with x hx hx'
    exact ((hx (uIcc_of_le (by positivity : 0 ≤ 𝓛) ▸ hx')).hasDerivAt.const_mul c).deriv.symm
  refine of_control hp he (hV.const_mul c) hdc (fun x hx y hy => ?_)
  change matchingDist (f x) (f y) ≤ _
  apply (matchingDist_le_pairingCost _ _ (hu x hx) (hu y hy)).trans
  rw [pairingCost_eq,Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg hc]
  have hb (i : Fin Q) : dist (u x i) (u y i) ≤ |V x - V y| := by
    rw [← Real.dist_eq]
    exact control_abs (g := fun t => u t i) (fun t ht s hs hts => hv t ht s hs hts i) hx hy
  calc
    _ ≤ Real.sqrt (∑ _ : Fin Q, |V x - V y| ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hb i) 2)
    _ = _ := by simp [Real.sqrt_mul (Nat.cast_nonneg (α := ℝ) Q), c, Real.sqrt_sq_eq_abs]

end LeanGeometry.QValued
