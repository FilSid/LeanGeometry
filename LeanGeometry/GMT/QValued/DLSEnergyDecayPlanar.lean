module

public import LeanGeometry.GMT.QValued.DLSComplexSlicingEnergy
public import LeanGeometry.GMT.QValued.DLSEnergyDecay
import LeanGeometry.GMT.QValued.DLSComplexPlanarBall
import LeanGeometry.GMT.QValued.DLSVariationLocal
import LeanGeometry.GMT.QValued.DLSVariationIntegrable

/-! # The sharp planar decay inequality

The comparison with a filling applies to almost every disk. Equipartition
then identifies twice the tangential energy with the radial derivative.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace Bornology
open scoped Topology ENNReal

variable {n Q : ℕ} [NeZero n] [NeZero Q] {U : Opens (Source 2)}
    {f : Source 2 → Sym (Source n) Q} {a : Source 2 → Fin Q → Source n}
    {L : Source 2 → Fin Q → Source 2 →L[ℝ] Source n} {x : Source 2} {R r : ℝ}

/-- The planar comparison bound on almost every concentric disk. -/
theorem dls_planar_ae_estimate (hb : IsBounded (U : Set (Source 2)))
    (hm : IsDirMinimizing U f)
    (hd : ∀ᵐ y ∂volume.restrict (U : Set (Source 2)), HasApproxQFDerivAt f (a y) (L y) y)
    (hx : ball x R ⊆ (U : Set (Source 2))) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      dlsBallEnergy f x r ≤ Q * r * dlsTangentialEnergy x r L := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,dls_ae_planar_boundary_energy
    (hm.sobolev.mono hx) (ae_restrict_of_ae_restrict_of_subset hx hd)] with r hr ht
  obtain ⟨b,ht,hb'⟩ := ht
  have hm' := hm.mono hb (U:=⟨ball x r,isOpen_ball⟩) ((ball_subset_ball hr.2.le).trans hx)
  exact dls_proposition_3_10_planar (NeZero.pos Q) hm' hm'.sobolev.hasBallEnergy ht hb'

/-- DLS (3.23) with the optimal exponent in dimension two. -/
theorem IsDirMinimizing.planar_radial_inequality (hm : IsDirMinimizing U f)
    (hb : IsBounded (U : Set (Source 2))) : DLSRadialInequality U f (1 / (Q:ℝ)) := by
  obtain ⟨_,_,_,_,hd⟩ := dls_memLp_derivative_labels hb hm.sobolev
  intro x R hR hx
  filter_upwards [dls_planar_ae_estimate hb hm hd hx,
    dls_planar_equipartition hb hm hd hR hx] with r hr he
  rw [he.deriv]
  have hq : 0 < (Q:ℝ) := by exact_mod_cast NeZero.pos Q
  norm_num
  field_simp
  linarith

/-- DLS (3.20) with the planar exponent, including Q = 1. -/
theorem IsDirMinimizing.planar_energy_decay (hm : IsDirMinimizing U f)
    (hb : IsBounded (U : Set (Source 2))) (hx : ball x R ⊆ (U : Set (Source 2)))
    (hr : 0 < r) (hr' : r ≤ R) :
    dlsBallEnergy f x r ≤ (r / R)^(2 / (Q:ℝ)) * dlsBallEnergy f x R := by
  simpa [div_eq_mul_inv] using
    dls_energy_decay hm.sobolev (hm.planar_radial_inequality hb) hx hr hr'

end LeanGeometry.QValued
