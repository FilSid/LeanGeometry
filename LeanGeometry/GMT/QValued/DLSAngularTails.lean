module

public import LeanGeometry.GMT.QValued.DLSAngularMoment

/-! # Quantitative tail bound for the angular data in (3.37) -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {d n Q : ℕ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q
local notation "B" => (Opens.mk (ball (0:X) 1) isOpen_ball)

private theorem moment_threshold {p C δ : ℝ} (hp : 2 < p)
    (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, M < t → (2*t)^2 ≤ δ / (C+1) * t^p := by
  let A := 4*(C+1)/δ
  have ha : 0 < A := by unfold A; positivity
  have h : 0 < p-2 := sub_pos.mpr hp
  refine ⟨A^((p-2)⁻¹),by positivity,fun t ht => ?_⟩
  have ht' : 0 < t := lt_trans (by positivity) ht
  have h' := Real.rpow_le_rpow (by positivity) ht.le h.le
  rw [Real.rpow_inv_rpow ha.le h.ne'] at h'
  calc
    _ = δ / (C+1) * (A*t^2) := by unfold A; field_simp; norm_num
    _ ≤ δ / (C+1) * (t ^ (p-2)*t^2) := by gcongr
    _ = δ / (C+1) * t^p := by
      rw [← Real.rpow_two t,← Real.rpow_add ht',sub_add_cancel]

private theorem normalized_moment {p C G : ℝ} (hG : 0 < G)
    {z : S → ℝ} (hz : ∀ θ, 0 ≤ z θ)
    (hi : Integrable (fun θ => z θ ^ p) σ)
    (h : (∫ θ : S, z θ ^ p ∂σ) ≤ C * (Real.sqrt G)^p) :
    Integrable (fun θ => (z θ / Real.sqrt G)^p) σ ∧
      (∫ θ : S, (z θ / Real.sqrt G)^p ∂σ) ≤ C := by
  simp_rw [Real.div_rpow (hz _) (Real.sqrt_nonneg G)]
  rw [integral_div]
  exact ⟨hi.div_const _,(div_le_iff₀ (by positivity)).mpr h⟩

private theorem second_moment {p C G : ℝ} (hp : 2 < p) (hG : 0 < G)
    {z : S → ℝ} (hz : ∀ θ, 0 ≤ z θ) (hm : MemLp z 2 σ)
    (hi : Integrable (fun θ => (z θ / Real.sqrt G)^p) σ)
    (h : (∫ θ : S, (z θ / Real.sqrt G)^p ∂σ) ≤ C) :
    (∫ θ : S, z θ ^ 2 ∂σ) ≤ ((σ).real univ + C) * G := by
  calc
    _ ≤ ∫ θ : S, (1+(z θ / Real.sqrt G)^p)*G ∂σ := by
      apply integral_mono hm.integrable_sq (((integrable_const _).add hi).mul_const _)
      intro θ
      let t := z θ / Real.sqrt G
      have ht : 0 ≤ t := div_nonneg (hz _) (Real.sqrt_nonneg _)
      have hle : t^2 ≤ 1+t^p := by
        rcases le_total 1 t with h₁|h₁
        · rw [← Real.rpow_two t]
          exact (Real.rpow_le_rpow_of_exponent_le h₁ hp.le).trans
            (le_add_of_nonneg_left zero_le_one)
        · exact (pow_le_one₀ ht h₁).trans (le_add_of_nonneg_right (by positivity))
      have he : t^2 * G = z θ ^ 2 := by
        unfold t
        rw [div_pow,Real.sq_sqrt hG.le,div_mul_cancel₀ _ hG.ne']
      exact he.symm.trans_le (mul_le_mul_of_nonneg_right hle hG.le)
    _ ≤ _ := by
      rw [integral_mul_const,integral_add (integrable_const _) hi,integral_const,smul_eq_mul,
        mul_one]
      gcongr

/-- A center with controlled L² oscillation and a uniform small-energy tail.
Any measurable error bounded by twice the distance to the center and zero in
the specified neighborhood has squared norm at most δ times the energy. -/
theorem dls_angular_tails_uniform (hd : 3 ≤ d+1) (Q : ℕ) [NeZero Q]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P M : ℝ, 0 ≤ P ∧ 0 < M ∧ ∀ (n : ℕ) [NeZero n] (u : S → Sym (Source n) Q) (G : ℝ),
      0 < G → HasSphereDirichletEnergy 1 u G →
      ∃ T, (∫ θ : S, matchingDist (u θ) T ^ 2 ∂σ) ≤ P * G ∧
        ∀ v : S → ℝ, MemLp v 2 σ →
          (∀ θ, matchingDist (u θ) T ≤ M * Real.sqrt G → v θ = 0) →
          (∀ θ, |v θ| ≤ 2 * matchingDist (u θ) T) →
          (∫ θ : S, v θ ^ 2 ∂σ) ≤ δ * G := by
  obtain ⟨p,C,hp,hC,h⟩ := dls_angular_moment_uniform hd Q
  obtain ⟨M,hM,hcut⟩ := moment_threshold hp hC hδ
  refine ⟨(σ).real univ + C,M,by positivity,hM,fun n _ u G hG hu => ?_⟩
  obtain ⟨T,hi,ht⟩ := h n u G hu
  let z (θ : S) := matchingDist (u θ) T
  have hz : ∀ θ, 0 ≤ z θ := fun θ => dist_nonneg (x:=u θ) (y:=T)
  obtain ⟨hi',ht'⟩ := normalized_moment hG hz hi ht
  obtain ⟨b,hb⟩ := hu.1.2.2
  refine ⟨T,second_moment hp hG hz (hb.2 T).1 hi' ht',fun v hv hzero hv' => ?_⟩
  have hs : 0 < Real.sqrt G := by positivity
  calc
    _ ≤ ∫ θ : S, (δ / (C+1) * (z θ / Real.sqrt G)^p)*G ∂σ := by
      apply integral_mono hv.integrable_sq ((hi'.const_mul _).mul_const _)
      intro θ
      by_cases hθ : z θ ≤ M * Real.sqrt G
      · change (v θ)^2 ≤ δ / (C+1) * (z θ / Real.sqrt G)^p * G
        rw [hzero θ hθ,zero_pow (by decide : 2 ≠ 0)]
        have := hz θ
        positivity
      have hh := hcut _ ((lt_div_iff₀ hs).mpr (lt_of_not_ge hθ))
      have he : (2 * (z θ / Real.sqrt G))^2 * G = (2 * z θ)^2 := by
        rw [← mul_div_assoc,div_pow,Real.sq_sqrt hG.le,div_mul_cancel₀ _ hG.ne']
      exact (sq_abs (v θ)).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) (hv' θ) 2).trans
        (he.symm.trans_le (mul_le_mul_of_nonneg_right hh hG.le)))
    _ ≤ _ := by
      rw [integral_mul_const,integral_const_mul]
      apply mul_le_mul_of_nonneg_right _ hG.le
      exact (mul_le_mul_of_nonneg_left (ht'.trans (le_add_of_nonneg_right zero_le_one))
        (by positivity : 0 ≤ δ / (C+1))).trans_eq (div_mul_cancel₀ _ (by positivity))

theorem dls_angular_tails (hd : 3 ≤ d+1) (Q n : ℕ) [NeZero Q] [NeZero n]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P M : ℝ, 0 ≤ P ∧ 0 < M ∧ ∀ (u : S → Sym (Source n) Q) (G : ℝ),
      0 < G → HasSphereDirichletEnergy 1 u G →
      ∃ T, (∫ θ : S, matchingDist (u θ) T ^ 2 ∂σ) ≤ P * G ∧
        ∀ v : S → ℝ, MemLp v 2 σ →
          (∀ θ, matchingDist (u θ) T ≤ M * Real.sqrt G → v θ = 0) →
          (∀ θ, |v θ| ≤ 2 * matchingDist (u θ) T) →
          (∫ θ : S, v θ ^ 2 ∂σ) ≤ δ * G := by
  obtain ⟨P,M,hP,hM,h⟩ := dls_angular_tails_uniform hd Q hδ
  exact ⟨P,M,hP,hM,h n⟩

end LeanGeometry.QValued
