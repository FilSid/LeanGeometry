module

public import LeanGeometry.GMT.QValued.DLSRateScalar

/-! # Scale-invariant height and energy in dimension two -/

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

/-- Height divided by the expected power at frequency α. -/
@[expose] def dlsRateHeight (f : X → Sym (Source n) Q) (x : X) (α t : ℝ) :=
  dlsHeight f x t / t^(2*α+1)

/-- Energy divided by the expected power at frequency α. -/
@[expose] def dlsRateEnergy (f : X → Sym (Source n) Q) (x : X) (α t : ℝ) :=
  dlsBallEnergy f x t / t^(2*α)

local notation "M" => dlsRateHeight f x α
local notation "E" => dlsRateEnergy f x α

theorem dls_rate_product (hr : 0 < r) (hp : 0 < H r) : E r = I r * M r := by
  unfold dlsRateEnergy dlsRateHeight dlsFrequency
  rw [Real.rpow_add_one hr.ne']
  field_simp

theorem dls_rate_height_deriv (hm : IsDirMinimizing V f)
    (hc : ContinuousOn f (ball x R)) (hr : r ∈ Ioo 0 R) (hp : 0 < H r) :
    HasDerivAt M ((2/r)*(I r-α)*M r) r := by
  have hr' := hr.1
  have hh := dls_hasDerivAt_height isBounded_ball hm hc (Subset.refl _) hr
  have ht := Real.hasDerivAt_rpow_const (p:=2*α+1) (Or.inl hr'.ne')
  have h := hh.div ht (Real.rpow_pos_of_pos hr' _).ne'
  unfold dlsRateHeight dlsFrequency
  convert h using 1
  norm_num only [Nat.cast_ofNat,add_sub_cancel]
  rw [Real.rpow_add_one hr'.ne']
  field_simp
  ring_nf

private theorem product_bounds {F G B : ℝ → ℝ} (hR : 0 < R) (ha : 0 < α)
    (hF : MonotoneOn F (Ioo 0 R)) (hG : MonotoneOn G (Ioo 0 R))
    (hp : ∀ t ∈ Ioo 0 R, 0 < F t) (hq : ∀ t ∈ Ioo 0 R, 0 < G t)
    (he : ∀ t ∈ Ioo 0 R, B t / t^(2*α) = F t * G t)
    (hb : ∀ t ∈ Ioo 0 R, B t ≤ B R) :
    ∃ K > (0:ℝ), ∀ t ∈ Ioo 0 R, F t ≤ K ∧ G t ≤ K := by
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr hR
  let C := B R / s^(2*α)
  have h (t : ℝ) (ht : t ∈ Ioo 0 R) (hst : s ≤ t) : F t * G t ≤ C := by
    have hb' : 0 ≤ B t := by
      rw [← div_mul_cancel₀ (B t) (Real.rpow_pos_of_pos ht.1 (2*α)).ne',he t ht]
      exact mul_nonneg (mul_pos (hp _ ht) (hq _ ht)).le (Real.rpow_nonneg ht.1.le _)
    rw [← he t ht]
    exact (div_le_div_of_nonneg_right (hb _ ht) (Real.rpow_nonneg ht.1.le _)).trans
      (div_le_div_of_nonneg_left (hb'.trans (hb _ ht)) (Real.rpow_pos_of_pos hs.1 _)
        (Real.rpow_le_rpow hs.1.le hst (by positivity)))
  let K := max (max (F s) (G s)) (max (C/G s) (C/F s))
  refine ⟨K,lt_max_of_lt_left (lt_max_of_lt_left (hp s hs)),fun t ht => ?_⟩
  rcases le_total t s with hts|hst
  · exact ⟨(hF ht hs hts).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hG ht hs hts).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  have h₁ : F t ≤ C/G s := (le_div_iff₀ (hq _ hs)).mpr
    ((mul_le_mul_of_nonneg_left (hG hs ht hst) (hp _ ht).le).trans (h t ht hst))
  have h₂ : G t ≤ C/F s := (le_div_iff₀' (hp _ hs)).mpr
    ((mul_le_mul_of_nonneg_right (hF hs ht hst) (hq _ ht).le).trans (h t ht hst))
  exact ⟨h₁.trans ((le_max_left _ _).trans (le_max_right _ _)),
    h₂.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

variable [NeZero n] [NeZero Q]

theorem dls_rate_bound (ha : 0 < α) (hR : 0 < R) (hm : IsDirMinimizing V f)
    (hp : ∀ t ∈ Ioo 0 R, 0 < H t)
    (hI : MonotoneOn I (Ioo 0 R)) (hM : MonotoneOn M (Ioo 0 R))
    (hn : ∀ t ∈ Ioo 0 R, α ≤ I t) :
    ∃ K > (0:ℝ), ∀ t ∈ Ioo 0 R, I t ≤ K ∧ M t ≤ K := by
  apply product_bounds (B:=D) hR ha hI hM (fun t ht => ha.trans_le (hn t ht))
    (fun t ht => div_pos (hp t ht) (Real.rpow_pos_of_pos ht.1 _))
    (fun t ht => dls_rate_product ht.1 (hp t ht))
  intro t ht
  have h := hm.planar_energy_decay isBounded_ball (Subset.refl _) ht.1 ht.2.le
  apply h.trans
  exact mul_le_of_le_one_left hm.sobolev.hasBallEnergy.nonneg
    (Real.rpow_le_one (div_nonneg ht.1.le hR.le)
      ((div_le_one hR).mpr ht.2.le) (by positivity))

end LeanGeometry.QValued
