module

public import LeanGeometry.GMT.QValued.DLSApproxConvergence

/-! # DLS Proposition 4.4 and the Lipschitz approximation of Proposition 2.5

We work on a bounded connected Lipschitz domain, with Q positive. The
metric is the exact product metric (4.3), and the data represent the actual
maps for every dense family of probes. The estimates use product form so
that a level of zero also makes sense. At p = ∞ the exceptional set is
eventually null. In (2.9) the rescaling to unit Lipschitz multiplier costs
an explicit factor Cᵖ.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Metric Set Topology Module TopologicalSpace
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {k : ℕ} {Ω : Opens (Source (k+1))}
local notation "X" => Source (k+1)
local notation "U" => (Ω : Set X)
local notation "ν" => volume.restrict U

/-- DLS Proposition 4.4. The three constants control the Lipschitz
constant, the exceptional measure, and the metric distance to the input,
respectively. All three are uniform in p and in the target dimension n.
For p = ∞ the conclusion gives a Lipschitz representative on Ω. -/
theorem dls_proposition_4_4 (hb : Bornology.IsBounded U) (hc : IsConnected U)
    (h : IsDLSLipschitzDomain Ω) (Q : ℕ) (hQ : 0 < Q) :
    ∃ C A : ℝ≥0, ∃ D : ℝ, 1 ≤ C ∧ 1 ≤ A ∧ 0 ≤ D ∧
      ∀ (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ℕ → Sym (Source n) Q), DenseRange T →
      ∀ f : X → Sym (Source n) Q, MemMetricSobolev U p f →
      ∃ (u z : DLSProbeData U p) (g : ℝ≥0 → X → Sym (Source n) Q)
        (v : ℝ≥0 → DLSProbeData U p),
        RepresentsDLSMap T f u ∧ RepresentsDLSMap T (fun _ => Sym.replicate Q 0) z ∧
        (∀ t, RepresentsDLSMap T (g t) (v t)) ∧ (∀ t, LipschitzWith (C*t) (g t)) ∧
        (∀ t, dist u (v t) ≤ D * dist u z) ∧ Tendsto v atTop (𝓝 u) ∧
        (p ≠ ∞ →
          (∀ t : ℝ≥0, (t : ℝ≥0∞)^p.toReal * ν (dlsMismatch f (g t)) ≤
            (A : ℝ≥0∞) * ‖dlsDerivativeSize u‖ₑ^p.toReal) ∧
          Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞)^p.toReal * ν (dlsMismatch f (g t)))
            atTop (𝓝 0)) ∧
        (p = ∞ → ∀ t : ℝ≥0, ‖dlsDerivativeSize u‖ₑ ≤ (t : ℝ≥0∞) → f =ᵐ[ν] g t) := by
  obtain ⟨C,A,hC,hA,H⟩ := dls_truncation hb hc h.charts Q hQ
  refine ⟨C,A * 4^(k+1),dlsTruncationConstant U C A,hC,
    one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by norm_num)),
    by unfold dlsTruncationConstant; positivity,?_⟩
  intro n p hp T hT f hf
  obtain ⟨u,hu⟩ := hf.exists_probeData hb T
  have hzero : LipschitzWith 0 (fun _ : X => Sym.replicate Q (0 : Source n)) :=
    LipschitzWith.const' _
  obtain ⟨z,hz⟩ := (memMetricSobolev_of_lipschitz U Ω.isOpen hb (K := 0)
    hzero.dist_le_mul p hf.1).1.exists_probeData hb T
  choose g hl he hm using H n p T hT f u hu
  choose v hv using fun t => (memMetricSobolev_of_lipschitz U Ω.isOpen hb
    (K := C*t) (hl t).dist_le_mul p hf.1).1.exists_probeData hb T
  have hs (t : ℝ≥0) : g t = (fun _ => Sym.replicate Q 0) ∨ ν (dlsMismatch f (g t)) <
      ν univ / 2 := by rw [Measure.restrict_apply_univ]; exact hm t
  obtain ⟨hd,ht⟩ := dls_truncation_convergence hb hT hu hz hA g v hv hl he hs
  refine ⟨u,z,g,v,hu,hz,hv,hl,hd,ht,?_,?_⟩
  · intro hpt
    simpa only [ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_ofNat] using
      dls_scaled_tail (B := fun t => dlsMismatch f (g t)) Ω.isOpen hf.1 hpt he
  intro hpt
  subst p
  intro t ht'
  exact ae_iff.mpr (dls_tail_top (B := fun t => dlsMismatch f (g t)) Ω.isOpen he t ht')


/-- Proposition 2.5 with explicit dependence on p after rescaling (4.6).
The first estimate even drops the nonnegative value term in (2.9).
The same approximant satisfies the two inequalities. -/
theorem dls_proposition_2_5 (hb : Bornology.IsBounded U) (hc : IsConnected U)
    (h : IsDLSLipschitzDomain Ω) (Q : ℕ) (hQ : 0 < Q) :
    ∃ C A : ℝ≥0, 1 ≤ C ∧ 1 ≤ A ∧ ∀ (n : ℕ) (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ →
      ∀ f : X → Sym (Source n) Q, MemMetricSobolev U p f →
      ∃ b : Fin (k+1) → X → ℝ, IsLeastSobolevBound U p f b ∧
      ∀ t : ℝ≥0, ∃ g : X → Sym (Source n) Q, LipschitzWith t g ∧
        (t : ℝ≥0∞)^p.toReal * ν (dlsMismatch f g) ≤
          (A : ℝ≥0∞) * (C : ℝ≥0∞)^p.toReal *
          ∫⁻ x, ‖Real.sqrt (∑ j, (b j x)^2)‖ₑ^p.toReal ∂ν ∧
        (t : ℝ≥0∞)^p.toReal * ν (dlsMismatch f g) ≤
          (A : ℝ≥0∞) * (C : ℝ≥0∞)^p.toReal *
          ∫⁻ x, ‖Real.sqrt (∑ j, (b j x)^2)‖ₑ^p.toReal + ‖dlsValueSize f x‖ₑ^p.toReal ∂ν := by
  obtain ⟨C,A,_,hC,hA,_,H⟩ := dls_proposition_4_4 hb hc h Q hQ
  refine ⟨C,A,hC,hA,fun n p hp ht f hf => ?_⟩
  let : Fact (1 ≤ p) := ⟨hp⟩
  let : ProperSpace (Sym (Source n) Q) := matching_properSpace
  let : Nonempty (Sym (Source n) Q) := ⟨f 0⟩
  let T := denseSeq (Sym (Source n) Q)
  have hT : DenseRange T := denseRange_denseSeq _
  obtain ⟨u,_,g,_,hu,_,_,hl,_,_,he,_⟩ := H n p T hT f hf
  obtain ⟨b,hb'⟩ := hf.exists_least_bound Ω.isOpen hb
  refine ⟨b,hb',fun t => ?_⟩
  let s := t / C
  have hts : C * s = t := mul_div_cancel₀ _ (zero_lt_one.trans_le hC).ne'
  have hp' := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' ht
  have hnorm : ‖dlsDerivativeSize u‖ₑ^p.toReal =
      ∫⁻ x, ‖Real.sqrt (∑ j, (b j x)^2)‖ₑ^p.toReal ∂ν := by
    rw [Lp.enorm_def,eLpNorm_eq_lintegral_rpow_enorm_toReal
      (zero_lt_one.trans_le hp).ne' ht (Lp.aestronglyMeasurable _),one_div,
      ENNReal.rpow_inv_rpow hp'.ne']
    exact lintegral_congr_ae ((hu.derivativeSize_eq Ω.isOpen hb hT hb').mono
      fun _ hx => congrArg (fun a : ℝ => ‖a‖ₑ^p.toReal) hx)
  have hle : (t : ℝ≥0∞)^p.toReal * ν (dlsMismatch f (g s)) ≤
      (A : ℝ≥0∞) * (C : ℝ≥0∞)^p.toReal *
        ∫⁻ x, ‖Real.sqrt (∑ j, (b j x)^2)‖ₑ^p.toReal ∂ν := by
    have he' := (he ht).1 s
    rw [hnorm] at he'
    rw [← hts,ENNReal.coe_mul,ENNReal.mul_rpow_of_nonneg _ _ hp'.le,
      mul_assoc,mul_comm (A : ℝ≥0∞),mul_assoc]
    exact mul_le_mul_right he' _
  exact ⟨g s,(hl s).weaken hts.le,hle,
    hle.trans (mul_le_mul_right (lintegral_mono fun _ => le_self_add) _)⟩

end LeanGeometry.QValued
