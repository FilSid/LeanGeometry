module

public import LeanGeometry.GMT.QValued.DLSMinCompactData
public import LeanGeometry.GMT.QValued.DLSBlend
import LeanGeometry.GMT.QValued.DLSJoin

/-! # Cutoff interpolation for intrinsic energies

A global Lipschitz left inverse returns the smooth affine combination of
the embedded maps to configuration space. Only the error multiplying the
squared distance depends on the derivative of the cutoff.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace Bornology
open scoped Topology NNReal ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ}
local notation "X" => Source m
local notation "Z" => Sym (Source n) Q
variable {Ω U : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
    {u : ℕ → Source m → Sym (Source n) Q}
    {b c : Fin m → Source m → ℝ} {A : Set (Source m)}
local notation "μΩ" => volume.restrict (Ω : Set X)
variable {N : ℕ} {K : ℝ≥0} {ξ : Sym (Source n) Q → Source N}
    {ρ : Source N → Sym (Source n) Q} {η : Source m → ℝ} {M : ℝ}

private theorem blend_norm_sq {u v : X → Source N} {G H : Fin m → X → Source N}
    {x : X} (hx : η x ∈ Icc 0 1)
    (hd : ‖fderiv ℝ η x‖ ≤ M) (j : Fin m) :
    ‖dlsBlendGradient 0 η (fun z => 1 - η z) u v G H j x‖^2 ≤
      3 * (‖G j x‖^2 + ‖H j x‖^2 + M^2 * dist (u x) (v x)^2) := by
  let e := EuclideanSpace.single j (1:ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have h : ‖fderiv ℝ η x e‖ ≤ M :=
    ((fderiv ℝ η x).le_opNorm _).trans (by rw [he,mul_one]; exact hd)
  have h' : fderiv ℝ (fun z => 1 - η z) x = - fderiv ℝ η x := by
    rw [fderiv_const_sub]
  unfold dlsBlendGradient
  simp only [h',neg_apply,add_neg_cancel,zero_smul,add_zero]
  have ha : ‖η x • G j x‖ ≤ ‖G j x‖ := by
    rw [norm_smul,Real.norm_of_nonneg hx.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2
  have hb : ‖(1 - η x) • H j x‖ ≤ ‖H j x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hx.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hx.1)
  have hc : ‖fderiv ℝ η x e • (u x - v x)‖ ≤ M * dist (u x) (v x) := by
    rw [norm_smul,dist_eq_norm]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)) 2).trans ?_
  nlinarith only [sq_nonneg (‖G j x‖ - ‖H j x‖),
    sq_nonneg (‖G j x‖ - M * dist (u x) (v x)),sq_nonneg (‖H j x‖ - M * dist (u x) (v x))]

private theorem blend_density (hξ : LipschitzWith 1 ξ) (hK : LipschitzWith K ρ)
    (hΩ : IsBounded (Ω : Set X)) (hf : IsSobolevBound Ω 2 f b)
    (hg : IsSobolevBound Ω 2 g c) (hη : ContDiff ℝ ∞ η)
    (hr : ∀ x, η x ∈ Icc 0 1) (hd : ∀ x, ‖fderiv ℝ η x‖ ≤ M) :
    ∃ a, IsLeastSobolevBound Ω 2
      (ρ ∘ dlsBlend 0 η (fun x => 1 - η x) (ξ ∘ f) (ξ ∘ g)) a ∧
      ∀ᵐ x ∂μΩ, (∑ j, (a j x)^2) ≤
        3 * (K:ℝ)^2 * ((∑ j, (b j x)^2) + (∑ j, (c j x)^2)) +
        (3 * (K:ℝ)^2 * m * M^2) * matchingDist (f x) (g x)^2 := by
  obtain ⟨G,hG⟩ := hf.vectorGradient hΩ one_le_two hξ
  obtain ⟨H,hH⟩ := hg.vectorGradient hΩ one_le_two hξ
  have hw := (hG.blend hH hΩ 0 (V:=univ) isOpen_univ (subset_univ _) hη.contDiffOn
    ((contDiff_const (c:=(1:ℝ))).sub hη).contDiffOn).retract hΩ hK
  obtain ⟨a,ha⟩ := (hw.memMetric one_le_two).exists_least_bound Ω.isOpen hΩ
  refine ⟨a,ha,?_⟩
  filter_upwards [ae_all_iff.mpr (ha.2 _ hw),ae_all_iff.mpr (fun j => (ha.1.1 j).2),
    ae_all_iff.mpr (hf.vectorGradient_le hΩ one_le_two hξ hG),
    ae_all_iff.mpr (hg.vectorGradient_le hΩ one_le_two hξ hH)] with x hle hn hb hc
  have hfg : dist ((ξ ∘ f) x) ((ξ ∘ g) x) ≤ matchingDist (f x) (g x) := by
    have hd' := hξ.dist_le_mul (f x) (g x)
    rw [NNReal.coe_one,one_mul] at hd'
    exact hd'
  calc
    _ ≤ ∑ j, 3 * (K:ℝ)^2 * ((b j x)^2 + (c j x)^2 +
        M^2 * matchingDist (f x) (g x)^2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hb' := pow_le_pow_left₀ (norm_nonneg _) (hb j) 2
      have hc' := pow_le_pow_left₀ (norm_nonneg _) (hc j) 2
      have hx := (blend_norm_sq (u:=ξ ∘ f) (v:=ξ ∘ g) (G:=G) (H:=H) (hr x)
        (hd x) j).trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hb' hc')
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hfg 2)
            (sq_nonneg M))) (by norm_num))
      refine (pow_le_pow_left₀ (hn j) (hle j) 2).trans ?_
      rw [mul_pow,mul_comm 3 ((K:ℝ)^2),mul_assoc]
      exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

/-- Smooth interpolation with exact endpoint values and a local energy
bound on every measurable part of the domain. -/
theorem dls_compact_blend (hξ : LipschitzWith 1 ξ) (hK : LipschitzWith K ρ)
    (hi : Function.LeftInverse ρ ξ) (hΩ : IsBounded (Ω : Set X))
    (hf : IsSobolevBound Ω 2 f b) (hg : IsSobolevBound Ω 2 g c)
    (hη : ContDiff ℝ ∞ η) (hr : ∀ x, η x ∈ Icc 0 1) (hd : ∀ x, ‖fderiv ℝ η x‖ ≤ M) :
    ∃ (w : X → Z) (a : Fin m → X → ℝ), IsLeastSobolevBound Ω 2 w a ∧
      (∀ x, η x = 1 → w x = f x) ∧ (∀ x, η x = 0 → w x = g x) ∧
      ∀ S ⊆ (Ω : Set X), dlsEnergyOn a S ≤
        3 * (K:ℝ)^2 * (dlsEnergyOn b S + dlsEnergyOn c S) +
        (3 * (K:ℝ)^2 * m * M^2) * (∫ x in S, matchingDist (f x) (g x)^2) := by
  obtain ⟨a,ha,h⟩ := blend_density hξ hK hΩ hf hg hη hr hd
  refine ⟨_,a,ha,?_,?_,?_⟩
  · intro x hx
    simp [dlsBlend,hx,hi _]
  · intro x hx
    simp [dlsBlend,hx,hi _]
  intro S hs
  have h1 := hf.integrable_density.mono_set hs
  have h2 := hg.integrable_density.mono_set hs
  have h3 := ((hf.memMetric one_le_two).memLp_distance (hg.memMetric one_le_two)).integrable_sq
  have h4 : IntegrableOn (fun x => matchingDist (f x) (g x)^2) S :=
    IntegrableOn.mono_set h3 hs
  have h5 : IntegrableOn (fun x => 3 * (K:ℝ)^2 * ((∑ j, (b j x)^2) + (∑ j, (c j x)^2))) S :=
    (h1.add h2).const_mul (3 * (K:ℝ)^2)
  have h6 := h4.const_mul (3 * (K:ℝ)^2 * m * M^2)
  unfold dlsEnergyOn
  rw [← integral_add h1 h2,← integral_const_mul,← integral_const_mul,
    ← integral_add h5 h6]
  exact integral_mono_ae (ha.1.integrable_density.mono_set hs) (h5.add h6)
    (ae_restrict_of_ae_restrict_of_subset hs h)

end LeanGeometry.QValued
