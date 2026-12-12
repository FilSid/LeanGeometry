module

public import LeanGeometry.GMT.QValued.DLSRateBounds
import LeanGeometry.GMT.QValued.DLSNonvanishing
import LeanGeometry.GMT.QValued.DLSCylindricalTangent

/-! # Planar frequency, height, and energy rates

DLS Proposition 5.2 with the center condition needed for positive D₀.
We work first on the full open interval of admissible radii.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Metric Filter Set Bornology
open scoped Topology
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "𝔹" => (ball (0:Source 2) 1)
local notation "𝒟" => (dlsUnitBall (Source 2))
local notation "X" => Source 2
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "𝓝₊" => 𝓝[>] (0:ℝ)

variable {n Q : ℕ} {α γ R r : ℝ} {x : X} {f g : X → Sym (Source n) Q}
local notation "V" => (Opens.mk (ball x R) isOpen_ball)
local notation "D" => dlsBallEnergy f x
local notation "H" => dlsHeight f x
local notation "I" => dlsFrequency f x

local notation "M" => dlsRateHeight f x α
local notation "E" => dlsRateEnergy f x α

/-- The three estimates (5.5) and (5.6) at one radius. -/
structure DLSRateBounds (f : X → Sym (Source n) Q) (x : X) (α γ C H₀ D₀ r : ℝ) : Prop where
  frequency : dlsFrequency f x r - α ∈ Icc (0:ℝ) (C*r^γ)
  height : dlsHeight f x r / r^(2*α+1) - H₀ ∈ Icc (0:ℝ) (C*r^γ)
  energy : dlsBallEnergy f x r / r^(2*α) - D₀ ∈ Icc (0:ℝ) (C*r^γ)

private theorem combine {C K H₀ : ℝ} (ha : 0 < α) (hγ : 0 < γ) (hC : 0 < C)
    (hr : 0 < r) (hh : 0 < H r)
    (hm : M r ≤ K) (hi : I r - α ∈ Icc (0:ℝ) (C*r^γ))
    (h : M r - H₀ ∈ Icc (0:ℝ) ((2*C/γ)*M r*r^γ)) :
    DLSRateBounds f x α γ (max C (max (2*C/γ*K) (C*K+α*(2*C/γ*K)))) H₀ (α*H₀) r := by
  have hM : 0 < M r := div_pos hh (Real.rpow_pos_of_pos hr _)
  have hr' := Real.rpow_nonneg hr.le γ
  have h₁ : M r - H₀ ≤ (2*C/γ*K)*r^γ :=
    h.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*C/γ)) hr')
  refine ⟨⟨hi.1,hi.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr')⟩,
    ⟨h.1,h₁.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hr')⟩,?_⟩
  change E r - α*H₀ ∈ _
  rw [dls_rate_product hr hh,show I r*M r-α*H₀ = (I r-α)*M r+α*(M r-H₀) by ring]
  refine ⟨add_nonneg (mul_nonneg hi.1 hM.le) (mul_nonneg ha.le h.1),?_⟩
  have hu := mul_le_mul hi.2 hm hM.le (mul_nonneg hC.le hr')
  exact le_trans (show _ ≤ (C*K+α*(2*C/γ*K))*r^γ from by
    linarith only [hu,mul_le_mul_of_nonneg_left h₁ ha.le])
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hr')

variable [NeZero n] [NeZero Q]

/-- The estimates for any positive limiting frequency on a planar disk. -/
theorem dls_rate_of_limit (hm : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hD : ∀ r ∈ Ioo 0 R, 0 < D r)
    (ha : 0 < α) (hl : Tendsto I 𝓝₊ (𝓝 α)) :
    ∃ γ > (0:ℝ), ∃ C > (0:ℝ), ∃ H₀ > (0:ℝ),
      ∀ r ∈ Ioo 0 R, DLSRateBounds f x α γ C H₀ (α*H₀) r := by
  have hp (t) (ht : t ∈ Ioo 0 R) :=
    dls_height_pos_of_energy isBounded_ball hm hc (Subset.refl _) ht (hD _ ht)
  have hac := dls_frequency_ac isBounded_ball hm hc (Subset.refl _) hp
  obtain ⟨_,_,_,_,hd⟩ := dls_memLp_derivative_labels isBounded_ball hm.sobolev
  have hI : MonotoneOn I (Ioo 0 R) := dls_ac_monotone hac
    ((dls_frequency_derivative isBounded_ball hm hc hd hR (Subset.refl _) hp).mono
      fun _ h => h.2.1)
  have hn (t) (ht : t ∈ Ioo 0 R) : α ≤ I t := by
    refine le_of_tendsto hl ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact hI ⟨hs.1,hs.2.trans ht.2⟩ ht hs.2.le
  have hder (t) (ht : t ∈ Ioo 0 R) :=
    dls_rate_height_deriv (α:=α) hm hc ht (hp _ ht)
  have hpos (t) (ht : t ∈ Ioo 0 R) : 0 < M t :=
    div_pos (hp _ ht) (Real.rpow_pos_of_pos ht.1 _)
  have hM := dls_rate_height_mono hder hn hpos
  obtain ⟨K,_,hb⟩ := dls_rate_bound ha hR hm hp hI hM hn
  obtain ⟨γ,hγ,hgap⟩ := dls_formula_5_11 ha hm hc hR hD
  obtain ⟨C,hC,hi⟩ := dls_rate_scalar hR hγ hac hl hn (fun t ht => (hb t ht).1) hgap
  obtain ⟨H₀,hH,h⟩ := dls_rate_height_scalar hR hγ hC hder hM hpos hi
  exact ⟨γ,hγ,_,lt_max_of_lt_left hC,H₀,hH,fun t ht =>
    combine ha hγ hC ht.1 (hp _ ht) (hb t ht).2
      ⟨sub_nonneg.mpr (hn t ht),hi t ht⟩ (h t ht)⟩

/-- Proposition 5.2 at a zero of the continuous representative. The
limiting energy D₀ = αH₀ is strictly positive. -/
theorem dls_proposition_5_2 (hm : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hz : f x = Sym.replicate Q 0) (hD : 0 < D R) :
    ∃ α > (0:ℝ), Tendsto I 𝓝₊ (𝓝 α) ∧
      ∃ γ > (0:ℝ), ∃ C > (0:ℝ), ∃ H₀ > (0:ℝ), ∃ D₀ > (0:ℝ), D₀ = α*H₀ ∧
        ∀ r ∈ Ioo 0 R, DLSRateBounds f x α γ C H₀ D₀ r := by
  have hn := hm.sobolev.hasBallEnergy.exists_nonzero (Ω:=V) isBounded_ball hD
  have he (r) (hr : r ∈ Ioo 0 R) := dls_ball_energy_pos isBounded_ball hm hc (Subset.refl _) hz hn hr
  obtain ⟨α,ha,_,hl⟩ := dls_theorem_3_19_planar hm hc hR hz he
  obtain ⟨γ,hγ,C,hC,H₀,hH,h⟩ := dls_rate_of_limit hm hc hR he ha hl.1
  exact ⟨α,ha,hl.1,γ,hγ,C,hC,H₀,hH,_,mul_pos ha hH,rfl,h⟩

end LeanGeometry.QValued
