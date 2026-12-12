module

public import LeanGeometry.GMT.QValued.DLSBranchMonomial

/-! # Merging two planar monomial sheets at a coincidence

The cut is a line through an arbitrary nonzero point of the covering
plane. The maps agree on this line, so the angular data is Lipschitz.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology NNReal
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "𝔻" => (ball (0:ℂ) 1)
local notation "𝔹" => (ball (0:Source 2) 1)
local notation "𝒟" => (dlsUnitBall (Source 2))

variable {n k P : ℕ} {A B : ℂ →L[ℝ] Source n} {v : ℂ}

private theorem switch_lipschitz {f g : ℝ → Source n} {σ : ℝ → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hg : LipschitzWith C g) (hσ : Continuous σ)
    (he : ∀ t, σ t = 0 → f t = g t) :
    LipschitzWith C (fun t => if 0 ≤ σ t then f t else g t) := by
  have hl (x y : ℝ) (hx : 0 ≤ σ x) (hy : σ y ≤ 0) : dist (f x) (g y) ≤ C * dist x y := by
    obtain ⟨t,ht,ht'⟩ := intermediate_value_uIcc (a:=x) (b:=y) hσ.continuousOn
      (mem_uIcc_of_ge hy hx)
    have hv : dist x t + dist t y = dist x y := by
      simp only [Real.dist_eq]
      rcases mem_uIcc.mp ht with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr h₁),abs_of_nonpos (sub_nonpos.mpr h₂),
          abs_of_nonpos (sub_nonpos.mpr (h₁.trans h₂))]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h₂),abs_of_nonneg (sub_nonneg.mpr h₁),
          abs_of_nonneg (sub_nonneg.mpr (h₁.trans h₂))]
        ring
    refine (dist_triangle _ (f t) _).trans ?_
    rw [← hv,mul_add]
    apply add_le_add (hf.dist_le_mul _ _)
    rw [he t ht']
    exact hg.dist_le_mul _ _
  apply LipschitzWith.of_dist_le_mul
  intro x y
  split_ifs with hx hy hy
  · exact hf.dist_le_mul _ _
  · exact hl x y hx (le_of_not_ge hy)
  · rw [dist_comm,dist_comm x]
    exact hl y x hy (le_of_not_ge hx)
  · exact hg.dist_le_mul _ _

private theorem phase_power_lipschitz (k : ℕ) :
    LipschitzWith k (fun t => dlsPhase t ^ k) := by
  have hp : LipschitzWith 1 dlsPhase := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (dlsPhase_deriv x).differentiableAt)
    intro x
    rw [(dlsPhase_deriv x).deriv]
    exact_mod_cast (dlsTangent_norm x).le
  have he : (fun t => dlsPhase t ^ k) = dlsPhase ∘ (fun t : ℝ => (k:ℝ) * t) := by
    funext t
    simp [dlsPhase,Complex.exp_nat_mul,mul_assoc]
  rw [he,← one_mul (k:ℝ≥0)]
  apply hp.comp
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp [Real.dist_eq,← mul_sub,abs_mul]

/-- Splice two monomials on opposite sides of the line through v. -/
@[expose] def dlsMerge (k : ℕ) (A B : ℂ →L[ℝ] Source n) (v z : ℂ) :=
  if 0 ≤ (z/v).im then A (z^(2*k)) else B (z^(2*k))

private theorem agree_line (hv : v ≠ 0) (he : A (v^(2*k)) = B (v^(2*k)))
    (z : ℂ) (hz : (z/v).im = 0) : A (z^(2*k)) = B (z^(2*k)) := by
  let t := (z/v).re
  have ht : (t:ℂ) = z/v := Complex.ext rfl (by simpa using hz.symm)
  have h : z^(2*k) = (t^(2*k)) • v^(2*k) := by
    rw [Complex.real_smul,Complex.ofReal_pow,ht,← mul_pow,div_mul_cancel₀ _ hv]
  rw [h,map_smul,map_smul,he]

theorem dlsMerge_smul (k : ℕ) (A B : ℂ →L[ℝ] Source n) (v z : ℂ) (t : ℝ) (ht : 0 < t) :
    dlsMerge k A B v (t • z) = t ^ ((2*k:ℕ):ℝ) • dlsMerge k A B v z := by
  have hp : (t • z)^(2*k) = (t^(2*k)) • z^(2*k) := by
    rw [Complex.real_smul,Complex.real_smul,Complex.ofReal_pow,mul_pow]
  have hi : (t • z / v).im = t * (z/v).im := by
    rw [Complex.real_smul,mul_div_assoc,Complex.mul_im]
    simp
  unfold dlsMerge
  rw [hp,map_smul,map_smul,hi,Real.rpow_natCast]
  simp only [mul_nonneg_iff_of_pos_left ht]
  split <;> rfl

theorem dlsMerge_angular (hv : v ≠ 0) (he : A (v^(2*k)) = B (v^(2*k))) :
    ∃ C, LipschitzWith C (dlsMerge k A B v ∘ dlsPhase) := by
  have hA := A.lipschitzWith.comp (phase_power_lipschitz (2*k))
  have hB := B.lipschitzWith.comp (phase_power_lipschitz (2*k))
  have hp : Continuous dlsPhase := by unfold dlsPhase; fun_prop
  exact ⟨_,switch_lipschitz (σ:=fun t => (dlsPhase t / v).im)
    (hA.weaken (le_max_left _ _)) (hB.weaken (le_max_right _ _)) (by fun_prop)
    (fun t => agree_line hv he _)⟩

theorem dlsMerge_regular (hk : 0 < k) (hv : v ≠ 0)
    (he : A (v^(2*k)) = B (v^(2*k))) :
    ContinuousOn (dlsMerge k A B v) 𝔻 ∧ ∃ D, DLSBallGradient (dlsMerge k A B v) D := by
  let u := dlsMerge k A B v
  let β : ℝ := (2*k:ℕ)
  have hβ : 0 < β := by unfold β; positivity
  obtain ⟨C,hC⟩ := dlsMerge_angular hv he
  have hp : (u ∘ dlsPhase) 𝓛 = (u ∘ dlsPhase) 0 := by
    rw [Function.comp_apply,Function.comp_apply,dlsPhase_period,dlsPhase_zero]
  have hu : u = dlsBranch β (u ∘ dlsPhase) := by
    funext z
    by_cases hz : z = 0
    · subst z
      rw [dlsBranch_zero hβ]
      simp [u,dlsMerge,zero_pow (by positivity : 2*k ≠ 0)]
    change u z = ‖z‖ ^ β • u (dlsPhase (dlsAngle z))
    unfold u β
    rw [← dlsMerge_smul _ _ _ _ _ _ (norm_pos_iff.mpr hz),Complex.real_smul,dlsPhase_dlsAngle]
  change ContinuousOn u 𝔻 ∧ ∃ D, DLSBallGradient u D
  rw [hu]
  exact ⟨(dlsBranch_continuous hβ hp hC.continuous.continuousOn).mono ball_subset_closedBall,
    _,dlsBranch_gradient hβ hC.lipschitzOnWith.absolutelyContinuousOnInterval hp
      (.of_bound (aestronglyMeasurable_deriv _ _) C (Eventually.of_forall fun _ =>
        norm_deriv_le_of_lipschitz hC))⟩

/-- Opposite roots in the covering disk give exactly the two original values,
also on the cutting line and at the origin. -/
theorem dlsMerge_pair (hv : v ≠ 0) (he : A (v^(2*k)) = B (v^(2*k))) (z : ℂ) :
    ({dlsMerge k A B v z} : Multiset (Source n)) + {dlsMerge k A B v (-z)} =
      {A ((z^2)^k)} + {B ((z^2)^k)} := by
  unfold dlsMerge
  rw [pow_mul,pow_mul,neg_sq,neg_div,Complex.neg_im]
  rcases lt_trichotomy (z/v).im 0 with hs|hs|hs
  · rw [ite_eq_right hs.not_ge,ite_eq_left (neg_nonneg.mpr hs.le),add_comm]
  · have h := agree_line hv he z hs
    rw [pow_mul] at h
    rw [ite_eq_left hs.ge,ite_eq_left (neg_nonneg.mpr hs.le),h]
  · rw [ite_eq_left hs.le,ite_eq_right (neg_lt_zero.mpr hs).not_ge]

end LeanGeometry.QValued
