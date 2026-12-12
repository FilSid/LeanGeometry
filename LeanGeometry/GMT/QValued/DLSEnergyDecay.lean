module

public import LeanGeometry.GMT.QValued.DLSFrequencyAC
import LeanGeometry.GMT.QValued.DLSVariationIntegrable
import LeanGeometry.GMT.QValued.DLSApproxDiffLocal
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # From the radial differential inequality to sharp energy decay

The argument for DLS (3.23) to (3.20) only uses absolute continuity.
Multiplication by the integrating factor avoids dividing by the energy
at radii where it can vanish.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology ENNReal

variable {β r R : ℝ} {F : ℝ → ℝ}

/-- Integrate an a.e. logarithmic derivative bound without positivity of F. -/
theorem dls_ac_growth (ha : AbsolutelyContinuousOnInterval F 0 R)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo 0 R), β * F t ≤ t * deriv F t)
    (hr : 0 < r) (hr' : r ≤ R) : F r ≤ (r/R)^β * F R := by
  have hR := hr.trans_le hr'
  have hs : uIcc r R ⊆ uIcc 0 R := by
    rw [uIcc_of_le hr',uIcc_of_le hR.le]
    exact Icc_subset_Icc hr.le le_rfl
  have hc : ContDiffOn ℝ 1 (fun t : ℝ => t ^ (-β)) (uIcc r R) := by
    rw [uIcc_of_le hr']
    exact contDiffOn_id.rpow_const_of_ne fun t ht => (hr.trans_le ht.1).ne'
  have hi : (r ^ (-β)) * F r ≤ (R ^ (-β)) * F R := by
    apply dls_ac_le hr' (hc.absolutelyContinuousOnInterval.mul (ha.mono hs))
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hr.le le_rfl) hd,
      ae_restrict_of_ae ha.ae_differentiableAt] with t ht ht' htf
    have ht₀ := hr.trans ht.1
    have htf' := htf ((uIcc_of_le hR.le).symm ▸ (show t ∈ Icc 0 R from ⟨ht₀.le,ht.2.le⟩))
    have hp := Real.hasDerivAt_rpow_const (p:=-β) (Or.inl ht₀.ne')
    rw [(hp.mul htf'.hasDerivAt).deriv]
    have he : t^(-β) = t^(-β - 1) * t := by
      rw [← Real.rpow_add_one ht₀.ne',sub_add_cancel]
    rw [he]
    convert mul_nonneg (Real.rpow_nonneg ht₀.le (-β-1)) (sub_nonneg.mpr ht') using 1
    ring
  rw [Real.rpow_neg hr.le,Real.rpow_neg hR.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr _)]
    at hi
  rwa [Real.div_rpow hr.le hR.le,div_eq_mul_inv,mul_assoc]

variable {m n Q : ℕ} {U : Opens (Source m)} {f : Source m → Sym (Source n) Q}
    {x : Source m} {α : ℝ}

/-- DLS (3.23), on every ball contained in the open domain. -/
@[expose] def DLSRadialInequality (U : Opens (Source m)) (f : Source m → Sym (Source n) Q)
    (α : ℝ) : Prop :=
  ∀ x R, 0 < R → ball x R ⊆ (U : Set (Source m)) →
    ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      ((m:ℝ) - 2 + 2*α) * dlsBallEnergy f x r ≤ r * deriv (dlsBallEnergy f x) r

/-- DLS (3.20) at arbitrary center and scale, including the outer radius. -/
theorem dls_energy_decay [NeZero m] (hf : MemMetricSobolev U 2 f)
    (hd : DLSRadialInequality U f α) (hx : ball x R ⊆ (U : Set (Source m)))
    (hr : 0 < r) (hr' : r ≤ R) :
    dlsBallEnergy f x r ≤ (r / R)^((m:ℝ)-2+2*α) * dlsBallEnergy f x R := by
  have hR := hr.trans_le hr'
  let V : Opens (Source m) := ⟨ball x R,isOpen_ball⟩
  have hF : MemMetricSobolev V 2 f := hf.mono hx
  obtain ⟨_,_,_,_,h⟩ := dls_memLp_derivative_labels isBounded_ball hF
  exact dls_ac_growth (dls_ball_energy_ac hF h hR.le (show ball x R ⊆ (V : Set (Source m)) from Subset.rfl)).1
    (hd _ _ hR hx) hr hr'

end LeanGeometry.QValued
