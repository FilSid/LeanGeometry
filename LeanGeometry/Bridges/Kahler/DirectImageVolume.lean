module

public import LeanGeometry.Bridges.Kahler.DirectImageChart
public import LeanGeometry.Bridges.Kahler.PositiveVolumeChart
import LeanGeometry.Geometry.Kahler.FirstChern
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-! # The positive volume determined by smooth chart densities

Euclidean chart densities for a measure determine a positive volume on
a complex manifold, with Euclidean coefficient equal to 2^d times the
complex coefficient. The overlap law and Ricci curvature are recovered
without assuming a Kähler metric on this manifold.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex MeasureTheory Function Set Filter
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

variable {d : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(d) Y]
    [IsManifold I(d) ω Y]

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

/-- Real Jacobian of the transition in the Euclidean model. -/
theorem euclideanChart_jacobian (e f : Chart d Y) {q : E(d)}
    (hq : q ∈ ((euclideanChart e).symm.trans (euclideanChart f)).source) :
    let T := (euclideanChart e).symm.trans (euclideanChart f)
    DifferentiableAt ℝ T q ∧ (fderiv ℝ T q).det =
      normSq (chartJac e f ((euclideanModelEquiv d).symm q)) := by
  let E := euclideanModelEquiv d
  let F := f.val ∘ e.val.symm
  have ht : E.symm q ∈ e.val.target ∧ e.val.symm (E.symm q) ∈ f.val.source := hq
  have hc : DifferentiableAt ℂ F (E.symm q) :=
    (chart_change_contDiffAt e f ht.1 ht.2).differentiableAt (by simp)
  have hr := ((E.hasFDerivAt.comp (E.symm q) (hc.restrictScalars ℝ).hasFDerivAt).comp q
    E.symm.hasFDerivAt)
  refine ⟨hr.differentiableAt, ?_⟩
  change (fderiv ℝ (E ∘ F ∘ E.symm) q).det = _
  have he : (fderiv ℝ (E ∘ F ∘ E.symm) q).toLinearMap =
      E.toLinearEquiv.toLinearMap.comp ((fderiv ℝ F (E.symm q)).toLinearMap.comp
        E.symm.toLinearEquiv.toLinearMap) :=
    congrArg ContinuousLinearMap.toLinearMap hr.fderiv
  change LinearMap.det _ = _
  rw [he]
  refine (LinearMap.det_conj (fderiv ℝ F (E.symm q)).toLinearMap E.toLinearEquiv).trans ?_
  rw [hc.fderiv_restrictScalars ℝ]
  change LinearMap.det ((fderiv ℂ F (E.symm q)).toLinearMap.restrictScalars ℝ) = _
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, chartJac, LinearMap.det_toMatrix']

/-- A smooth positive density in every holomorphic chart of a single
measure determines a positive volume. Its curvature equals the local
negative complex Hessian of the log density. -/
theorem exists_positiveVolume_of_chart_densities
    (ν : @Measure Y (borel Y)) (m : Chart d Y → V(d) → ℝ)
    (hμ : letI : MeasurableSpace Y := borel Y
      ∀ e : Chart d Y, let a := euclideanChart e
      (ν.restrict a.source).map a = (volume.restrict a.target).withDensity
        (fun q ↦ ENNReal.ofReal (m e ((euclideanModelEquiv d).symm q))))
    (hd : ∀ e, ContDiffOn ℝ ∞ (m e) e.val.target)
    (hp : ∀ e, ∀ z ∈ e.val.target, 0 < m e z) :
    ∃ Ω : PositiveVolume d Y, ∀ e, ∀ z ∈ e.val.target,
      m e z = 2 ^ d * Ω.density e z ∧
      (ricciVolume Ω).val e z = -localDDC (Real.log ∘ m e) z := by
  classical
  have hchange (e f : Chart d Y) (z : V(d)) (hz : z ∈ e.val.target)
      (hx : e.val.symm z ∈ f.val.source) :
      m e z = normSq (chartJac e f z) * m f (f.val (e.val.symm z)) := by
    let a := euclideanChart e
    let b := euclideanChart f
    let T := a.symm.trans b
    let E := euclideanModelEquiv d
    let J := fun q ↦ normSq (chartJac e f (E.symm q))
    have hc : ContinuousOn J T.source := by
      intro q hq
      have ht : E.symm q ∈ e.val.target ∧ e.val.symm (E.symm q) ∈ f.val.source := hq
      exact (continuous_normSq.continuousAt.comp ((chartJac_holomorphic e f ht.1 ht.2).continuousAt.comp
        E.symm.continuousAt)).continuousWithinAt
    have hj (p : E(d)) (h : p ∈ T.source) : J p = |(fderiv ℝ T p).det| := by
      rw [(euclideanChart_jacobian e f h).2, abs_of_nonneg (normSq_nonneg _)]
    have he := map_transition_of_restrict_map ν (euclideanChart e) (euclideanChart f)
    dsimp only at he
    rw [hμ e,hμ f,restrict_withDensity T.open_source.measurableSet,
      restrict_withDensity T.open_target.measurableSet,
      Measure.restrict_restrict_of_subset (show T.source ⊆ a.target from fun _ h ↦ h.1),
      Measure.restrict_restrict_of_subset (show T.target ⊆ b.target from fun _ h ↦ h.1)] at he
    have h := eqOn_density_mul_jacobian T (fun _ h ↦ (euclideanChart_jacobian e f h).1)
      (f := m e ∘ E.symm) (g := m f ∘ E.symm) hc hj
      ((hd e).continuousOn.comp E.symm.continuous.continuousOn (fun _ h ↦ h.1))
      ((hd f).continuousOn.comp E.symm.continuous.continuousOn (fun _ h ↦ h.1))
      (fun _ h ↦ (hp e _ h.1).le) (fun _ h ↦ (hp f _ h.1).le) he
    have hq : E z ∈ T.source := by
      change E.symm (E z) ∈ e.val.target ∧ e.val.symm (E.symm (E z)) ∈ f.val.source
      rw [E.symm_apply_apply]
      exact ⟨hz,hx⟩
    have hx' := h hq
    change m e (E.symm (E z)) = normSq (chartJac e f (E.symm (E z))) *
      m f (E.symm (E (f.val (e.val.symm (E.symm (E z)))))) at hx'
    simpa only [E.symm_apply_apply] using hx'
  have h2 := pow_pos (show (0 : ℝ) < 2 from zero_lt_two) d
  let Ω : PositiveVolume d Y := {
    density := fun e ↦ e.val.target.indicator (fun z ↦ m e z / 2 ^ d)
    off := fun _ _ h ↦ indicator_of_notMem h _
    positive := fun e z hz ↦ by rw [indicator_of_mem hz]; exact div_pos (hp e z hz) h2
    smooth := fun e z hz ↦ by
      apply (((hd e).contDiffAt (e.val.open_target.mem_nhds hz)).div_const
        ((2 : ℝ) ^ d)).congr_of_eventuallyEq
      exact (e.val.open_target.eventually_mem hz).mono fun _ h ↦ indicator_of_mem h _
    change := fun e f z hz hx ↦ by
      rw [indicator_of_mem hz, indicator_of_mem (f.val.map_source hx), hchange e f z hz hx,
        mul_div_assoc] }
  have he (e : Chart d Y) (z : V(d)) (hz : z ∈ e.val.target) :
      m e z = 2 ^ d * Ω.density e z := by
    dsimp only [Ω]
    rw [indicator_of_mem hz, mul_div_cancel₀ _ h2.ne']
  refine ⟨Ω,fun e z hz ↦ ⟨he e z hz, ?_⟩⟩
  have hlog : Real.log ∘ m e =ᶠ[𝓝 z]
      fun y ↦ Real.log ((2 : ℝ) ^ d) + Real.log (Ω.density e y) := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    rw [comp_apply,he e y hy,Real.log_mul h2.ne' (Ω.positive e y hy).ne']
  rw [ricciVolume_apply Ω e hz,localDDC_congr hlog,
    localDDC_const_add _ (fun y ↦ Real.log (Ω.density e y))]
  rfl

/-- If the base carries a reference Kähler metric, the measure recovered
from the chart densities is the actual measure of the positive volume
for that metric. -/
theorem measureOfVolume_eq_of_chart_densities [T2Space Y] [SigmaCompactSpace Y]
    {b : ↥(closedForms d Y)} (hb : IsPositiveForm b)
    (ν : @Measure Y (borel Y)) (Ω : PositiveVolume d Y)
    (hμ : letI : MeasurableSpace Y := borel Y
      ∀ e : Chart d Y, let a := euclideanChart e
      (ν.restrict a.source).map a = (volume.restrict a.target).withDensity
        (fun q ↦ ENNReal.ofReal (2 ^ d * Ω.density e ((euclideanModelEquiv d).symm q)))) :
    hb.measureOfVolume Ω = ν := by
  have h (p : Y) : (hb.measureOfVolume Ω).restrict (chartAt V(d) p).source =
      ν.restrict (chartAt V(d) p).source := by
    let e := achart V(d) p
    let a := euclideanChart e
    change (hb.measureOfVolume Ω).restrict a.source = ν.restrict a.source
    rw [hb.measureOfVolume_chart Ω p, ← hμ e]
    exact map_symm_map_of_ae_mem_source a (ae_restrict_mem a.open_source.measurableSet)
  obtain ⟨s,hs,hcover⟩ : ∃ s : Set Y, s.Countable ∧ ⋃ y ∈ s, (chartAt V(d) y).source = univ :=
    countable_cover_nhds_of_sigmaCompact fun y : Y ↦ chart_source_mem_nhds V(d) y
  have he := (Measure.restrict_biUnion_congr hs).mpr (fun p _ ↦ h p)
  rwa [hcover,Measure.restrict_univ,Measure.restrict_univ] at he

end LeanGeometry.Kahler
