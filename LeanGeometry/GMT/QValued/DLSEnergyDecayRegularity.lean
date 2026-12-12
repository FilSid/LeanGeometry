module

public import LeanGeometry.GMT.QValued.DLSEnergyDecayInterior
public import LeanGeometry.GMT.QValued.DLSEnergyDecayLocal
import LeanGeometry.GMT.QValued.DLSVariationIntegrable

/-! # Interior regularity of planar Dirichlet minimizers

The planar theorem uses the sharp filling estimate. In general dimensions
the same argument reduces the regularity theorem to a comparison against
tangential energy on almost every interior sphere.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {α C : ℝ} {U : Opens (Source m)} {f : Source m → Sym (Source n) Q}

/-- Theorem 0.9 in dimension two with the endpoint Q = 1 included.
The domain can be unbounded and need not have a regular boundary. -/
theorem dls_theorem_0_9_planar [NeZero n] [NeZero Q] {V : Opens (Source 2)}
    {F : Source 2 → Sym (Source n) Q} (hm : IsDirMinimizing V F) :
    DLSInteriorHolder V F (1 / (Q:ℝ≥0)) :=
  dls_theorem_0_9_planar_local fun _ _ _ hx => hm.mono_bounded isBounded_ball hx

/-- Restricting the all-centers estimate to a smaller open set. -/
theorem DLSRadialInequality.mono {V : Opens (Source m)} (h : DLSRadialInequality U f α)
    (hs : V ≤ U) : DLSRadialInequality V f α :=
  fun x R hR hx => h x R hR (hx.trans (SetLike.coe_subset_coe.mpr hs))

/-- DLS Theorem 0.9 from (3.23) on any open set. -/
theorem dls_theorem_0_9_of_radial_inequality [NeZero m] (hα : 0 < α)
    (hf : MemMetricSobolev U 2 f) (hd : DLSRadialInequality U f α) :
    DLSInteriorHolder U f ⟨α,hα.le⟩ :=
  dls_interior_holder_of_radial_inequality hα fun _ _ _ hx => ⟨hf.mono hx,hd.mono hx⟩

/-- The a.e. form of (3.19) needed for the decay argument. -/
@[expose] def DLSTangentialComparison (U : Opens (Source m))
    (f : Source m → Sym (Source n) Q) (C : ℝ) : Prop :=
  ∀ x R, 0 < R → ball x R ⊆ (U : Set (Source m)) →
    ∀ (a : Source m → Fin Q → Source n) (L : Source m → Fin Q → Source m →L[ℝ] Source n),
    (∀ᵐ y ∂volume.restrict (ball x R), HasApproxQFDerivAt f (a y) (L y) y) →
    ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      dlsBallEnergy f x r ≤ C * r * dlsTangentialEnergy x r L

/-- The planar comparison does not require a globally chosen derivative. -/
theorem IsDirMinimizing.planar_tangential_comparison [NeZero n] [NeZero Q]
    {V : Opens (Source 2)} {F : Source 2 → Sym (Source n) Q}
    (hm : IsDirMinimizing V F) : DLSTangentialComparison V F Q := by
  intro x R _ hx a L hd
  have hm' := hm.mono_bounded (U:=⟨ball x R,isOpen_ball⟩) isBounded_ball hx
  exact dls_planar_ae_estimate isBounded_ball hm' hd Subset.rfl

/-- Stationarity gives 2 r T = r D' + (m-2) D, hence comparison gives
the radial bound with any exponent α at most 1/C - (m-2). -/
theorem dls_radial_inequality_of_tangential_estimate [NeZero m] (hC : 0 < C)
    (hα : α ≤ 1/C - ((m:ℝ) - 2)) (hm : IsDirMinimizing U f)
    (hc : DLSTangentialComparison U f C) : DLSRadialInequality U f α := by
  intro x R hR hx
  let V : Opens (Source m) := ⟨ball x R,isOpen_ball⟩
  have hm' := hm.mono_bounded (U:=V) isBounded_ball hx
  have hs : ball x R ⊆ (V : Set (Source m)) := Subset.rfl
  obtain ⟨a,L,_,_,hd⟩ := dls_memLp_derivative_labels isBounded_ball hm'.sobolev
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hc x R hR hx a L hd,
    dls_proposition_3_2 isBounded_ball hm' hd hs,
    dls_ae_tangential_energy isBounded_ball hm'.sobolev hd hs,
    (dls_ball_energy_ac hm'.sobolev hd hR.le hs).2] with r hr he hS hT hD
  have hnn : 0 ≤ dlsBallEnergy f x r :=
    (hm.sobolev.mono ((ball_subset_ball hr.2.le).trans hx)).hasBallEnergy.nonneg
  have hi : 1/C * dlsBallEnergy f x r ≤ r * dlsTangentialEnergy x r L := by
    rw [one_div,inv_mul_le_iff₀ hC,← mul_assoc]
    exact he
  rw [hT] at hi
  rw [hD.deriv]
  linarith only [hi,hS.1,mul_le_mul_of_nonneg_right hα hnn]

/-- The interior regularity theorem follows for any comparison constant
with 1/C greater than m-2, including the sharp planar constant Q. -/
theorem dls_interior_holder_of_tangential_estimate [NeZero m] (hC : 0 < C)
    (hα : 0 < α) (hαC : α ≤ 1/C - ((m:ℝ) - 2)) (hm : IsDirMinimizing U f)
    (hc : DLSTangentialComparison U f C) : DLSInteriorHolder U f ⟨α,hα.le⟩ :=
  dls_theorem_0_9_of_radial_inequality hα hm.sobolev
    (dls_radial_inequality_of_tangential_estimate hC hαC hm hc)

end LeanGeometry.QValued
