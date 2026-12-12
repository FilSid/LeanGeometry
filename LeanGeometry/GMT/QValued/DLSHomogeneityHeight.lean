module

public import LeanGeometry.GMT.QValued.DLSHomogeneityForward
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The dependence of height and frequency on the degree of homogeneity -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {x y : Source m} {r R α : ℝ}
local notation "X" => Source m
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "B" => ball x R
local notation "μB" => volume.restrict B

theorem dls_dilate_lipschitz (t : ℝ) :
    LipschitzWith ‖t‖₊ (dilate (Q := Q) (E := Source n) t) := by
  apply dls_lipschitz_sym_map
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm,← smul_sub,norm_smul,dist_eq_norm]
  exact le_rfl

/-- The distance is exactly homogeneous under simultaneous dilation. -/
theorem dls_matchingDist_dilate (t : ℝ) (P Z : Sym (Source n) Q) :
    matchingDist (dilate t P) (dilate t Z) = |t| * matchingDist P Z := by
  have h (s : ℝ) (A C : Sym (Source n) Q) :
      matchingDist (dilate s A) (dilate s C) ≤ |s| * matchingDist A C := by
    rw [← Real.norm_eq_abs]
    exact (dls_dilate_lipschitz s).dist_le_mul A C
  apply le_antisymm (h t P Z)
  by_cases ht : t = 0
  · rw [ht,abs_zero,zero_mul]
    exact (dist_nonneg (x := dilate 0 P) (y := dilate 0 Z))
  have hh := h t⁻¹ (dilate t P) (dilate t Z)
  rw [dilate_mul,dilate_mul,inv_mul_cancel₀ ht,dilate_one,dilate_one,abs_inv] at hh
  exact (le_inv_mul_iff₀ (abs_pos.mpr ht)).mp hh

theorem dls_dilate_zero (t : ℝ) :
    dilate t (Sym.replicate Q (0 : Source n)) = Sym.replicate Q 0 := by
  apply Subtype.ext
  change Multiset.map (t • ·) (Sym.replicate Q (0 : Source n)).val = _
  rw [Sym.val_replicate,Multiset.map_replicate,smul_zero]

theorem IsDLSHomogeneous.ray (h : IsDLSHomogeneous f x R α)
    {t : ℝ} (hr : r ∈ Ioo 0 R) (ht : t ∈ Ioo 0 R) (θ : S) :
    f (x + t • (θ:X)) = dilate ((t / r) ^ α) (f (x + r • (θ:X))) := by
  have he : x + (t / r) • ((x + r • (θ:X)) - x) = x + t • (θ:X) := by
    rw [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hr.1.ne']
  have hh := h _ (mem_ball.mpr ((dls_dist_polar x hr.1.le θ).trans_lt hr.2))
    _ (div_pos ht.1 hr.1) (he.symm ▸ mem_ball.mpr ((dls_dist_polar x ht.1.le θ).trans_lt ht.2))
  rwa [he] at hh

/-- Height scales as the power m-1+2α. -/
theorem IsDLSHomogeneous.height (h : IsDLSHomogeneous f x R α)
    {t : ℝ} (hr : r ∈ Ioo 0 R) (ht : t ∈ Ioo 0 R) :
    dlsHeight f x t = (t / r) ^ (((m-1 : ℕ):ℝ) + α * 2) * dlsHeight f x r := by
  have ht' := div_pos ht.1 hr.1
  have hθ (θ : S) :
      matchingDist (f (x + t • (θ:X))) (Sym.replicate Q 0) ^ 2 =
      ((t / r) ^ α)^2 * matchingDist (f (x + r • (θ:X))) (Sym.replicate Q 0) ^ 2 := by
    rw [h.ray hr ht θ]
    have he := dls_matchingDist_dilate ((t / r) ^ α) (f (x + r • (θ:X))) (Sym.replicate Q 0)
    rw [dls_dilate_zero] at he
    rw [he,mul_pow,sq_abs]
  unfold dlsHeight dlsSurfaceIntegral
  simp_rw [hθ]
  rw [integral_const_mul,Real.rpow_add ht',Real.rpow_natCast,
    show (t / r) ^ (α * 2) = ((t / r) ^ α)^2 from by
      simpa using Real.rpow_mul_natCast ht'.le α 2,div_pow]
  have h₀ := hr.1
  field_simp

/-- Reverse direction of Corollary 3.16, by comparing the height
derivative with the derivative of its power law. -/
theorem IsDLSHomogeneous.frequency [NeZero m] (h : IsDLSHomogeneous f x R α)
    (hb : IsBounded (Ω : Set X)) (hmin : IsDirMinimizing Ω f) (hcont : ContinuousOn f Ω)
    (hx : B ⊆ (Ω : Set X)) (hr : r ∈ Ioo 0 R) (hp : 0 < dlsHeight f x r) :
    dlsFrequency f x r = α := by
  let β : ℝ := ((m-1 : ℕ):ℝ) + α * 2
  have h₀ := hr.1
  have he : dlsHeight f x =ᶠ[𝓝 r] fun t => (t/r) ^ β * dlsHeight f x r :=
    (isOpen_Ioo.eventually_mem hr).mono fun _ ht => h.height hr ht
  have hd := (((hasDerivAt_id' r).div_const r).rpow_const (p := β)
    (Or.inl (div_pos h₀ h₀).ne')).mul_const (dlsHeight f x r)
  have hh := (dls_hasDerivAt_height hb hmin hcont hx hr).unique (hd.congr_of_eventuallyEq he)
  rw [div_self h₀.ne',Real.one_rpow,mul_one] at hh
  unfold β at hh
  rw [Nat.cast_sub (NeZero.one_le : 1 ≤ m),Nat.cast_one] at hh
  unfold dlsFrequency
  field_simp at hh ⊢
  linarith

/-- DLS Corollary 3.16 in the positive-height regime. -/
theorem dls_corollary_3_16 [NeZero m] (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hcont : ContinuousOn f Ω)
    (hR : 0 < R) (hx : B ⊆ (Ω : Set X)) (hp : ∀ s ∈ Ioo 0 R, 0 < dlsHeight f x s) :
    (∀ s ∈ Ioo 0 R, dlsFrequency f x s = α) ↔ IsDLSHomogeneous f x R α :=
  ⟨dls_homogeneous_of_frequency hb hmin hcont hR hx hp,
    fun h s hs => h.frequency hb hmin hcont hx hs (hp s hs)⟩

end LeanGeometry.QValued
