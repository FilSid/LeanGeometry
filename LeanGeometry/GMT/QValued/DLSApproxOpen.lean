module

public import LeanGeometry.GMT.QValued.DLSApprox
import LeanGeometry.GMT.QValued.DistanceProbes
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! # DLS Proposition 2.5 on bounded Lipschitz open sets

Connectedness is unnecessary when the input value term is retained.
Cut off high values as well as high maximal gradients and use the
Lebesgue number of a finite chart cover for pairs in different patches.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Metric Set Topology Module TopologicalSpace
open TauCeti
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {k : ℕ} {Ω : Opens (Source (k+1))}
local notation "X" => Source (k+1)
local notation "U" => (Ω : Set X)
local notation "ν" => volume.restrict U

private theorem dls_open_small (hb : Bornology.IsBounded U) (h : HasDLSBoundaryCharts Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℕ → W1p volume Ω 1,
      ∃ S : Set X, S ⊆ U ∧ (∀ᵐ x ∂ν, x ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, dist x y < δ → ∀ i, ∀ L : ℝ, 0 ≤ L →
        DLSLocalGradient (w i) x L → DLSLocalGradient (w i) y L →
        |W1p.value (w i) x - W1p.value (w i) y| ≤ C * L * dist x y := by
  let B := closure U
  choose P hp hx hP using fun x : B => dls_hajlasz_near h x x.property
  obtain ⟨s,hs⟩ := hb.isCompact_closure.elim_finite_subcover P hp
    (fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩,hx _⟩)
  let V : s → Set X := fun i => P i
  have hcov : B ⊆ ⋃ i, V i := by
    intro x hx'
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hs hx')
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
  obtain ⟨δ,hδ,hsmall⟩ := lebesgue_number_lemma_of_metric (c := V) hb.isCompact_closure
    (fun i => hp i) hcov
  choose D _ hD using fun i : s => hP i
  obtain ⟨M,hM⟩ := (finite_range D).bddAbove
  refine ⟨δ,hδ,max M 0,by positivity,fun w => ?_⟩
  choose S hs' hs'' using fun i j => hD i (w j)
  let R := {x | x ∈ Ω ∧ ∀ i j, x ∈ S i j}
  refine ⟨R,fun _ hx' => hx'.1,(ae_restrict_mem Ω.isOpen.measurableSet).and
    (ae_all_iff.mpr fun i => ae_all_iff.mpr (hs' i)), ?_⟩
  intro x hx' y hy hxy j L hL hG hG'
  obtain ⟨i,hi⟩ := hsmall x (subset_closure hx'.1)
  exact (hs'' i j x ⟨hx'.2 i j,hi (mem_ball_self hδ)⟩ y ⟨hy.2 i j,hi (mem_ball'.mpr hxy)⟩
    L hL hG hG').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((hM (mem_range_self i)).trans (le_max_left _ _)) hL) dist_nonneg)

/-- The two cutoffs also give Lipschitz approximants at p = ∞.
The null set in the agreement property is independent of t. -/
theorem dls_open_lip_family (hb : Bornology.IsBounded U) (h : IsDLSLipschitzDomain Ω)
    (Q : ℕ) (hQ : 0 < Q) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (n : ℕ) (p : ℝ≥0∞) (T : ℕ → Sym (Source n) Q), DenseRange T →
      ∀ (f : X → Sym (Source n) Q) (u : DLSProbeData U p), RepresentsDLSMap T f u →
      ∃ g : ℝ≥0 → X → Sym (Source n) Q, (∀ t, LipschitzWith (C*t) (g t)) ∧
        ∀ᵐ x ∂ν, ∀ t : ℝ≥0, x ∉ dlsMaximalBad u t →
          ‖dlsValueSize f x‖ₑ ≤ t → f x = g t x := by
  obtain ⟨δ,hδ,D,hD,H⟩ := dls_open_small hb h.charts
  obtain ⟨K,hK,hExt⟩ := dls_theorem_1_7 (k+1) Q hQ
  let F := volume.real (ball (0 : X) 1)
  let M := max (D*F) (2/δ)
  have hM : 0 ≤ M := le_trans (by positivity) (le_max_right _ _)
  let C : ℝ≥0 := ⟨M,hM⟩
  refine ⟨max 1 (K*C),le_max_left _ _,fun n p T hT f u hf => ?_⟩
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  choose w hw hg using hf.probe_one_le hb hT
  obtain ⟨S,_,hs,hLip⟩ := H w
  let A (t : ℝ≥0) := {x | x ∈ S ∧ (∀ i, W1p.value (w i) x = matchingDist (f x) (T i)) ∧
    x ∉ dlsMaximalBad u t ∧ ‖dlsValueSize f x‖ₑ ≤ t}
  have HL (t : ℝ≥0) : LipschitzOnWith (C*t) f (A t) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change dist (f x) (f y) ≤ M * (t : ℝ) * dist x y
    rcases lt_or_ge (dist x y) δ with hxy|hxy
    · refine (matchingDist_le_iff_probes T hT _ _ _).mpr fun i => ?_
      rw [← hx.2.1 i,← hy.2.1 i]
      have hgrad (z : X) (hz : z ∈ A t) :=
        dls_local_gradient_of_maximal (t := t) (x := z) hb
          ((Lp.memLp _).integrable hf.1.1) (hg i) (le_of_not_gt hz.2.2.1)
      refine (hLip x hx.1 y hy.1 hxy i (F*t) (mul_nonneg measureReal_nonneg t.coe_nonneg)
        (hgrad x hx) (hgrad y hy)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) t.coe_nonneg) dist_nonneg
    have hval (z : X) (hz : z ∈ A t) : dist (f z) (Sym.replicate Q 0) ≤ t := by
      have hv := ENNReal.toReal_mono ENNReal.coe_ne_top hz.2.2.2
      rw [toReal_eNorm, Real.norm_eq_abs,ENNReal.coe_toReal] at hv
      exact (le_abs_self _).trans hv
    refine (dist_triangle_right (f x) (f y) (Sym.replicate Q 0)).trans
      ((add_le_add (hval x hx) (hval y hy)).trans ?_)
    have h2 : 2 ≤ M * dist x y := ((div_le_iff₀ hδ).mp (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left hxy hM)
    rw [← two_mul,mul_right_comm M]
    exact mul_le_mul_of_nonneg_right h2 t.coe_nonneg
  choose g hl he _ using fun t => hExt n (A t) f (C*t) (HL t)
  refine ⟨g,fun t => (hl t).weaken ?_,?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_left (le_max_right _ _) _
  filter_upwards [hs,ae_all_iff.mpr hw] with x hx hv t ht hz
  exact he t ⟨hx,hv,ht,hz⟩


/-- Countably many global Lipschitz maps cover the input almost everywhere
by their coincidence sets. This includes the endpoint p = ∞. -/
theorem dls_lipschitz_coincidences (hb : Bornology.IsBounded U) (h : IsDLSLipschitzDomain Ω)
    {Q n : ℕ} (hQ : 0 < Q) {p : ℝ≥0∞} {f : X → Sym (Source n) Q}
    (hf : MemMetricSobolev U p f) :
    ∃ (g : ℕ → X → Sym (Source n) Q) (K : ℕ → ℝ≥0), (∀ i, LipschitzWith (K i) (g i)) ∧
      ∀ᵐ x ∂ν, ∃ i, f x = g i x := by
  let : ProperSpace (Sym (Source n) Q) := matching_properSpace
  let : Nonempty (Sym (Source n) Q) := ⟨f 0⟩
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let T := denseSeq (Sym (Source n) Q)
  obtain ⟨u,hu⟩ := hf.exists_probeData hb T
  obtain ⟨C,_,H⟩ := dls_open_lip_family hb h Q hQ
  obtain ⟨g,hl,he⟩ := H n p T (denseRange_denseSeq _) f u hu
  let G := (U).indicator (dlsDerivativeSize u)
  have hG : Integrable G := (integrable_indicator_iff Ω.isOpen.measurableSet).mpr
    ((Lp.memLp _).integrable hf.1)
  refine ⟨fun i => g i,fun i => C*i,fun i => hl _,?_⟩
  filter_upwards [he,ae_restrict_of_ae
    (ae_maximalFunction_lt_top volume G hG.hasFiniteIntegral.ne)] with x hx hmx
  let a := max (maximalFunction volume G x) ‖dlsValueSize f x‖ₑ
  have ha : a ≠ ∞ := (max_lt hmx (eNorm_lt_top)).ne
  obtain ⟨j,hj⟩ := exists_nat_ge a.toNNReal
  have hja : a ≤ ((j : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal ha]
    exact ENNReal.coe_le_coe.mpr hj
  exact ⟨j,hx _ (not_lt.mpr ((le_max_left _ _).trans hja)) ((le_max_right _ _).trans hja)⟩

/-- DLS (2.9) for arbitrary bounded Lipschitz open sets, with the explicit
p-dependent coefficient obtained by rescaling the level. -/
theorem dls_proposition_2_5_open (hb : Bornology.IsBounded U)
    (h : IsDLSLipschitzDomain Ω) (Q : ℕ) (hQ : 0 < Q) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (n : ℕ) (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ →
      ∀ f : X → Sym (Source n) Q, MemMetricSobolev U p f →
      ∃ b : Fin (k+1) → X → ℝ, IsLeastSobolevBound U p f b ∧
      ∀ t : ℝ≥0, ∃ g : X → Sym (Source n) Q, LipschitzWith t g ∧
        (t : ℝ≥0∞)^p.toReal * ν (dlsMismatch f g) ≤
          (C : ℝ≥0∞)^p.toReal * 4^(k+1) *
          ∫⁻ x, ‖Real.sqrt (∑ j, (b j x)^2)‖ₑ^p.toReal + ‖dlsValueSize f x‖ₑ^p.toReal ∂ν := by
  obtain ⟨C,hC,H⟩ := dls_open_lip_family hb h Q hQ
  refine ⟨C,hC,fun n p hp ht f hf => ?_⟩
  let : ProperSpace (Sym (Source n) Q) := matching_properSpace
  let : Nonempty (Sym (Source n) Q) := ⟨f 0⟩
  let T := denseSeq (Sym (Source n) Q)
  have hT : DenseRange T := denseRange_denseSeq _
  obtain ⟨u,hu⟩ := hf.exists_probeData hb T
  obtain ⟨g,hl,he⟩ := H n p T hT f u hu
  obtain ⟨b,hb'⟩ := hf.exists_least_bound Ω.isOpen hb
  refine ⟨b,hb',fun t => ?_⟩
  let s := t / C
  have hts : C * s = t := mul_div_cancel₀ _ (zero_lt_one.trans_le hC).ne'
  have hp0 := (zero_lt_one.trans_le hp).ne'
  have hp' := ENNReal.toReal_pos hp0 ht
  have hm : ν (dlsMismatch f (g s)) ≤ ν (dlsMaximalBad u s) +
      ν {x | (s : ℝ≥0∞) ≤ ‖dlsValueSize f x‖ₑ} := by
    refine le_trans ?_ (measure_union_le _ _)
    apply measure_mono_ae
    filter_upwards [he] with x hx hn
    exact or_iff_not_imp_left.mpr fun hm' => le_of_not_gt fun hlt => hn (hx s hm' hlt.le)
  have hG := (dls_scaled_tail (A := 1) (u := u) (B := dlsMaximalBad u) Ω.isOpen hp ht
    (fun _ => by rw [ENNReal.coe_one,one_mul]; exact Measure.restrict_le_self _)).1 s
  rw [ENNReal.coe_one,one_mul,Lp.eNorm_def,eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ht
    (Lp.aestronglyMeasurable _),one_div,ENNReal.rpow_inv_rpow hp'.ne'] at hG
  have hV := mul_meas_ge_le_pow_eLpNorm' ν hp0 ht (f := dlsValueSize f) s
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ht hu.valueSize_memLp.aestronglyMeasurable,
    one_div,ENNReal.rpow_inv_rpow hp'.ne'] at hV
  refine ⟨g s,(hl s).weaken hts.le,?_⟩
  have heq := hu.derivativeSize_eq Ω.isOpen hb hT hb'
  rw [← hts,ENNReal.coe_mul,ENNReal.mul_rpow_of_nonneg _ _ hp'.le,mul_assoc,
    mul_assoc,lintegral_add_right' _ (hu.valueSize_memLp.aestronglyMeasurable.aemeasurable.eNorm.pow_const _),
    mul_add]
  apply mul_le_mul_right
  refine (mul_le_mul_right hm _).trans ?_
  rw [mul_add]
  refine add_le_add (hG.trans_eq (congrArg _ (lintegral_congr_ae ?_)))
    (hV.trans (le_mul_of_one_le_left' (one_le_pow₀ (by norm_num))))
  exact heq.mono fun _ hx => congrArg (fun a : ℝ => ‖a‖ₑ^p.toReal) hx

end LeanGeometry.QValued
