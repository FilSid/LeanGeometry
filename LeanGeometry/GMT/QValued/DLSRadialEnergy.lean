module

public import LeanGeometry.GMT.QValued.DLSRadialWeak
public import LeanGeometry.GMT.QValued.DLSSphereEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Energy bound for the radial competitor in DLS Proposition 3.10

For m ≥ 3 this gives the constant 1/(m−2) before the improvement step.
The analogous annulus estimate also covers the planar case.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff Topology

variable {m : ℕ}
local notation "X" => Source m
local notation "S" => (sphere (0 : X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
variable [NeZero m] {x : Source m} {a R : ℝ} {Ω : Set (Source m)}
variable {Q : ℕ} {E : Type*} [NormedAddCommGroup E]

omit [NeZero m] in
private theorem radial_weight_eq (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) :
    t^(m-1) * (t⁻¹)^2 = t^(m-3) := by
  rw [show t^(m-1) = t^(m-3)*t^2 by rw [← pow_add,show m-3+2 = m-1 by omega]]
  field_simp

omit [NeZero m] in
theorem IsDLSShell.radial_weight (h : IsDLSShell x a R Ω) (ha : 3 ≤ m ∨ 0 < a) :
    IntegrableOn (fun t => t^(m-1) * (t⁻¹)^2) (Ioo a R) := by
  rcases ha with hm|ha
  · exact (((show Continuous fun t : ℝ => t^(m-3) by fun_prop).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self).congr_fun
        (fun _ ht => (radial_weight_eq hm (h.nonneg.trans_lt ht.1)).symm) measurableSet_Ioo
  · have hi : ContinuousOn (fun t : ℝ => t⁻¹) (Icc a R) :=
      continuousOn_id.inv₀ (fun t (ht : t ∈ Icc a R) => (ha.trans_le ht.1).ne')
    exact ((((continuous_pow _).continuousOn).mul (hi.pow _)).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self

/-- The coordinate bounds lift with the sharp inverse-radius factor. -/
theorem IsSphereSobolevBound.radial (hm : 2 ≤ m) (h : IsDLSShell x a R Ω)
    (ha : 3 ≤ m ∨ 0 < a) {u : S → Sym E Q} {b : Fin m → S → ℝ}
    (hb : IsSphereSobolevBound 2 u b) :
    IsSobolevBound Ω 2 (u ∘ dlsDirection x)
      (fun j y => (dist y x)⁻¹ * b j (dlsDirection x y)) := by
  have hi {g : S → ℝ} (hg : MemLp g 2 σ) := h.memLp_product (w := fun t => t⁻¹)
    (by fun_prop) (h.radial_weight ha) hg
  constructor
  · intro j
    refine ⟨hi (hb.1 j).1, ?_⟩
    filter_upwards [ae_restrict_of_ae (dls_ae_direction x (hb.1 j).2)] with y hy
    exact mul_nonneg (inv_nonneg.mpr dist_nonneg) hy
  intro T
  obtain ⟨hu,hd⟩ := hb.2 T
  refine ⟨h.memLp_lift hu,fun j => ?_⟩
  obtain ⟨g,hg,hw,hg'⟩ := hd j
  refine ⟨_,hi hg,hw.radial hm h (hu.integrable one_le_two) (hg.integrable one_le_two),?_⟩
  filter_upwards [ae_restrict_of_ae (dls_ae_direction x hg')] with y hy
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr dist_nonneg)]
  exact mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr dist_nonneg)

/-- Sobolev regularity up to and across the center when m ≥ 3. -/
theorem MemSphereSobolev.radial (hm : 2 ≤ m) (h : IsDLSShell x a R Ω)
    (ha : 3 ≤ m ∨ 0 < a) {u : S → Sym E Q} (hu : MemSphereSobolev 2 u) :
    MemMetricSobolev Ω 2 (u ∘ dlsDirection x) := by
  let := matchingMetric Q E
  let : MeasurableSpace (Sym E Q) := borel _
  obtain ⟨hp,hmeas,b,hb⟩ := hu
  exact ⟨hp, (dls_aemeasurable_direction x hmeas).restrict, _, hb.radial hm h ha⟩

omit [NeZero m] in
theorem HasDirichletEnergy.le_bound_integral {u : Source m → Sym E Q} {D : ℝ}
    (hD : HasDirichletEnergy Ω u D) {b : Fin m → X → ℝ} (hb : IsSobolevBound Ω 2 u b) :
    D ≤ ∫ y in Ω, ∑ j, b j y ^ 2 := by
  obtain ⟨_,c,hc,rfl⟩ := hD
  apply integral_mono_ae (integrable_finsetSum _ (fun j _ => (hc.1.1 j).1.integrable_sq))
    (integrable_finsetSum _ (fun j _ => (hb.1 j).1.integrable_sq))
  filter_upwards [ae_all_iff.mpr (hc.2 b hb),
    ae_all_iff.mpr (fun j => (hc.1.1 j).2)] with y hle hpos
  exact Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (hpos j) (hle j) _)

/-- Exact radial integral appearing in the energy upper bound on every shell. -/
theorem IsSphereSobolevBound.radial_energy (hm : 2 ≤ m) (h : IsDLSShell x a R Ω)
    (ha : 3 ≤ m ∨ 0 < a) {u : S → Sym E Q} {b : Fin m → S → ℝ}
    (hb : IsSphereSobolevBound 2 u b) {D : ℝ}
    (hD : HasDirichletEnergy Ω (u ∘ dlsDirection x) D) :
    D ≤ (∫ t in Ioo a R, t^(m-1) * (t⁻¹)^2) * ∫ θ : S, ∑ j, b j θ ^ 2 ∂σ := by
  have hb' := hb.radial hm h ha
  refine (hD.le_bound_integral hb').trans_eq ?_
  rw [h.integral_spheres (integrable_finsetSum _ (fun j _ => (hb'.1 j).1.integrable_sq)),
    ← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht0 := h.nonneg.trans_lt ht.1
  simp only [dls_direction_polar x ht0,dls_dist_polar x ht0.le,mul_pow,
    ← Finset.mul_sum,integral_const_mul,mul_assoc]

/-- Radial competitor in dimension m ≥ 3 on a ball of arbitrary radius and center. -/
theorem HasSphereDirichletEnergy.radial (hm : 3 ≤ m) (x : X) (hR : 0 < R)
    {u : S → Sym E Q} {E₀ : ℝ} (he : HasSphereDirichletEnergy R u E₀) :
    ∃ D, HasDirichletEnergy (ball x R) (u ∘ dlsDirection x) D ∧
      D ≤ R / ((m:ℝ) - 2) * E₀ := by
  have h := IsDLSShell.ball x hR
  obtain ⟨hu,b,hb,rfl⟩ := he
  have hm' : 2 ≤ m := by omega
  have hf := hu.radial hm' h (Or.inl hm)
  obtain ⟨D,hD,-⟩ := hf.existsUnique_dirichletEnergy isOpen_ball isBounded_ball
  refine ⟨D,hD,(hb.1.radial_energy hm' h (Or.inl hm) hD).trans_eq ?_⟩
  have hi : (∫ t in Ioo (0:ℝ) R, t^(m-1) * (t⁻¹)^2) = R^(m-2) / ((m:ℝ) - 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioo
      (show EqOn (fun t : ℝ => t^(m-1)*(t⁻¹)^2) (fun t => t^(m-3)) (Ioo 0 R)
        from fun _ ht => radial_weight_eq hm ht.1),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
      integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, show m-3+1 = m-2 by omega,
      Nat.cast_sub hm]
    norm_num
    ring
  rw [hi,← mul_assoc,show R^(m-1) = R^(m-2)*R by
    rw [← pow_succ,show m-2+1 = m-1 by omega]]
  congr 1
  have hpos : (2:ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  field_simp

end LeanGeometry.QValued
