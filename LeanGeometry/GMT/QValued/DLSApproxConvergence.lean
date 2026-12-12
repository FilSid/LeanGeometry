module

public import LeanGeometry.GMT.QValued.DLSApproxDistance

/-! # Strong convergence of Lipschitz truncations in the DLS metric -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Metric Set Topology Module TopologicalSpace
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {p : ℝ≥0∞} {Ω : Opens (Source m)}
    {T : ℕ → Sym (Source n) Q} {u v z : DLSProbeData (Ω : Set (Source m)) p}
    {f g : Source m → Sym (Source n) Q}
local notation "ν" => volume.restrict (Ω : Set (Source m))

/-- Uniform multiplier in the distance estimate. It depends on the
domain and the two geometric constants, independently of p and n. -/
@[expose] def dlsTruncationConstant (Ω : Set (Source m)) (C A : ℝ≥0) : ℝ :=
  1 + m + (min 1 (volume.real Ω / 2))⁻¹ * max 1 (volume.real Ω) +
    (diam Ω + m) * (C * ((A : ℝ) * 4^m))

variable [Fact (1 ≤ p)]

/-- Quantitative uniform boundedness and convergence, at all exponents
including infinity. -/
theorem dls_truncation_convergence (hb : Bornology.IsBounded (Ω : Set (Source m)))
    (hT : DenseRange T) (hf : RepresentsDLSMap T f u)
    (hz : RepresentsDLSMap T (fun _ => Sym.replicate Q 0) z)
    {C A : ℝ≥0} (hA : 1 ≤ A)
    (g : ℝ≥0 → Source m → Sym (Source n) Q)
    (v : ℝ≥0 → DLSProbeData (Ω : Set (Source m)) p)
    (hg : ∀ t, RepresentsDLSMap T (g t) (v t))
    (hl : ∀ t, LipschitzWith (C*t) (g t))
    (he : ∀ t, ν (dlsMismatch f (g t)) ≤ (A : ℝ≥0∞) * volume (dlsMaximalBad u t))
    (hm : ∀ t, g t = (fun _ => Sym.replicate Q 0) ∨ ν (dlsMismatch f (g t)) < ν univ / 2) :
    (∀ t, dist u (v t) ≤ dlsTruncationConstant (Ω : Set (Source m)) C A * dist u z) ∧
      Tendsto v atTop (𝓝 u) := by
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let B (t : ℝ≥0) := dlsMismatch f (g t)
  let D := (min 1 ((ν).real univ / 2))⁻¹
  let R := (diam (Ω : Set (Source m)) + m) * (C : ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  let M (t : ℝ≥0) := dlsOnNorm p ν (B t) (fun _ => 1)
  have H (t : ℝ≥0) : dist u (v t) ≤
      dlsOnNorm p ν (B t) (dlsValueSize f) +
      m * dlsOnNorm p ν (B t) (dlsDerivativeSize u) +
      D * dist u z * M t + R * ((t : ℝ) * M t) := by
    refine (dls_truncation_distance hb hT hf (hg t) hz (hl t) (hm t)).trans_eq ?_
    unfold D R M B
    rw [NNReal.coe_mul]
    ring
  obtain ⟨hbound,hlim,habs⟩ := dls_truncation_tails (B := B) Ω.isOpen hf.1.1 hA he
  have hsize := dls_size_le_dist hb hT hz u
  constructor
  · intro t
    have hv := (dlsOnNorm_le (B t) hf.valueSize_memLp).trans (hf.valueSize_le_dist hz hT)
    have hg' := dlsOnNorm_le (B t) (Lp.memLp (dlsDerivativeSize u))
    rw [← Lp.norm_def] at hg'
    have hM : M t ≤ max 1 ((ν).real univ) := dlsOnNorm_one_le hf.1.1 _
    have ht := (hbound t).trans (mul_le_mul_of_nonneg_left hsize (by positivity))
    refine (H t).trans ((add_le_add
      (add_le_add (add_le_add hv (mul_le_mul_of_nonneg_left (hg'.trans hsize)
        (Nat.cast_nonneg m))) (mul_le_mul_of_nonneg_left hM (by positivity)))
      (mul_le_mul_of_nonneg_left ht hR)).trans_eq ?_)
    unfold dlsTruncationConstant D R
    simp only [measureReal_def,Measure.restrict_apply_univ]
    ring
  · rw [tendsto_iff_dist_tendsto_zero]
    have hF := habs _ hf.valueSize_memLp
    have hG := habs _ (Lp.memLp (dlsDerivativeSize u))
    have hM := habs (fun _ => (1:ℝ)) (memLp_const _)
    have hsum := ((hF.add (hG.const_mul (m : ℝ))).add
      (hM.const_mul (D * dist u z))).add (hlim.const_mul R)
    simp only [mul_zero,add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => dist_nonneg) (fun t => (dist_comm _ _).trans_le (H t))

end LeanGeometry.QValued
