module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchVolume
public import LeanGeometry.Geometry.Complex.ReflectionPowerVolume
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.WithDensity

/-! # Volume measure on a branch chart of a circle reduction

The normal power pushes the lifted Hermitian volume to the density given by
the coarse log volume, counted with the full stabilizer multiplicity.
Properness makes the density integrable on compact subsets across the branch.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart

open MeasureTheory KAWA Set Filter Complex MulAction
open scoped ContDiff Manifold Topology ComplexOrder ENNReal

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    {C : hw.CircleQuotientChart u hgen t x} {D : Submodule ℂ (Fin m → ℂ)}
    (P : C.BranchPowerChart D)

local notation "V" => (Fin m → ℂ)
local notation "r" => (Nat.card (linearFixingSubgroup C.ρ D))
local notation "dV" => (MeasureTheory.volume : Measure V)
local notation "Q" => P.B.normalPower
local notation "J" => (fun z ↦
  normSq (LinearMap.det (ContinuousLinearMap.toLinearMap (fderiv ℂ Q z))))

private theorem ae_normal_ne_zero :
    ∀ᵐ z ∂(dV).restrict P.U, (P.B.e z).1 ≠ 0 := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp only [ne_eq, not_not]
  let L : V →ₗ[ℂ] ℂ := (LinearMap.fst ℂ ℂ D).comp P.B.e.toLinearEquiv.toLinearMap
  apply Measure.addHaar_submodule dV ((LinearMap.ker L).restrictScalars ℝ)
  intro h
  have he : (P.B.e (P.B.e.symm (1, 0))).1 = 0 :=
    Submodule.eq_top_iff'.mp h (P.B.e.symm (1, 0))
  rw [P.B.e.apply_symm_apply] at he
  exact one_ne_zero he

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (q : Chart (m + 1) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

private theorem measurable_logVolume : Measurable P.logVolume := by
  have hm : Measurable P.logVolumeRemainder := by
    apply measurable_of_restrict_of_restrict_compl P.isOpen_image_normalPower.measurableSet
    · exact (P.continuousOn_logVolumeRemainder hh hp).domRestrict.measurable
    have he : (Q '' P.U)ᶜ.domRestrict P.logVolumeRemainder = fun _ ↦ 0 := by
      funext b
      change P.logVolumeRemainder b.val = 0
      unfold logVolumeRemainder
      rw [Function.extend_apply']
      rintro ⟨z, hz⟩
      exact b.property ⟨z.val, z.property, hz⟩
    rw [he]
    exact measurable_const
  unfold logVolume
  simp only [normSq_eq_norm_sq]
  fun_prop

/-- The reduced Hermitian volume pushes forward to the chart volume with
multiplicity the order of the pointwise fixing subgroup. -/
theorem map_normalPower_withDensity_det_reducedMatrix :
    (((dV).restrict P.U).withDensity
      (fun z ↦ ENNReal.ofReal (C.reducedMatrix z).det.re)).map Q =
      (r : ℝ≥0∞) • ((dV).restrict (Q '' P.U)).withDensity
        (fun b ↦ ENNReal.ofReal (Real.exp (P.logVolume b))) := by
  let := C.finite
  have hq := P.B.contDiff_normalPower.continuous.measurable
  have hJ : Measurable (fun z ↦ ENNReal.ofReal (J z)) := by
    simp only [P.B.det_fderiv_normalPower, normSq_eq_norm_sq]
    fun_prop
  have hmap : (((dV).restrict P.U).withDensity (fun z ↦ ENNReal.ofReal (J z))).map Q =
      (r : ℝ≥0∞) • (dV).restrict (Q '' P.U) := by
    rw [← restrict_withDensity P.isOpen_U.measurableSet]
    conv_lhs => rw [← P.B.preimage_image_normalPower P.invariant]
    rw [← Measure.restrict_map hq P.isOpen_image_normalPower.measurableSet,
      ← Measure.restrict_smul]
    exact congrArg (fun ν : Measure V ↦ ν.restrict (Q '' P.U))
      (P.B.map_normalPower_withDensity dV)
  rw [← withDensity_smul_measure]
  apply Measure.map_withDensity_eq_withDensity hq hJ
    (P.measurable_logVolume hh hp).exp.ennreal_ofReal hmap
  filter_upwards [ae_restrict_mem P.isOpen_U.measurableSet, P.ae_normal_ne_zero] with z hz hne
  rw [mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    P.exp_logVolume_mul_normSq_det hh hp hz hne]

/-- The density of the chart volume is locally integrable even at the branch. -/
theorem locallyIntegrableOn_exp_logVolume :
    LocallyIntegrableOn (fun b ↦ Real.exp (P.logVolume b)) (Q '' P.U) := by
  let := C.finite
  apply (locallyIntegrableOn_iff P.isOpen_image_normalPower.isLocallyClosed).mpr
  intro K hK hk
  have hs : Q ⁻¹' K ⊆ P.U := by
    rw [← P.B.preimage_image_normalPower P.invariant]
    exact preimage_mono hK
  have hc := P.B.isProperMap_normalPower.isCompact_preimage hk
  have hpos (z : V) (hz : z ∈ Q ⁻¹' K) : 0 < (C.reducedMatrix z).det.re :=
    (Complex.pos_iff.mp (C.reducedMatrix_spec (P.subset (hs hz))).1.det_pos).1
  have hcont : ContinuousOn (fun z ↦ (C.reducedMatrix z).det.re) (Q ⁻¹' K) := by
    have hlog : ContinuousOn (fun z ↦ Real.log (C.reducedMatrix z).det.re) (Q ⁻¹' K) :=
      fun _ hz ↦
        (C.contDiffAt_log_det_reducedMatrix (P.subset (hs hz))).continuousAt.continuousWithinAt
    exact (Real.continuous_exp.comp_continuousOn hlog).congr fun z hz ↦
      (Real.exp_log (hpos z hz)).symm
  have hi := hcont.integrableOn_compact (μ := dV) hc
  have hfin := (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (ae_restrict_of_forall_mem hc.measurableSet fun z hz ↦ (hpos z hz).le)).mpr hi
  have he := congrArg (fun ν : Measure V ↦ ν K)
    (P.map_normalPower_withDensity_det_reducedMatrix hh hp)
  rw [Measure.map_apply P.B.contDiff_normalPower.continuous.measurable hk.measurableSet,
    withDensity_apply _ hc.measurableSet, Measure.restrict_restrict_of_subset hs,
    smul_apply, smul_eq_mul, withDensity_apply _ hk.measurableSet,
    Measure.restrict_restrict_of_subset hK] at he
  apply (lintegral_ofReal_ne_top_iff_integrable
    (P.measurable_logVolume hh hp).exp.aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).mp
  intro htop
  apply hfin
  exact he.trans ((congrArg (fun s : ℝ≥0∞ ↦ (r : ℝ≥0∞) * s) htop).trans
    (ENNReal.mul_top (Nat.cast_ne_zero.mpr Nat.card_pos.ne')))

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart
