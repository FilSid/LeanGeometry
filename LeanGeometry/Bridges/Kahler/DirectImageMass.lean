module

public import LeanGeometry.Bridges.Kahler.DirectImageIntegral
public import LeanGeometry.Bridges.Kahler.ConeVolume
import LeanGeometry.Bridges.Kahler.FiberVarianceStokes

/-! # Smooth mass of a family of positive volumes

Each volume is expressed relative to a fixed one. The transition factor
on a fiber chart cancels from the ratio. The parameter only needs to
range over an open set of a real normed space.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(r) X]
    [IsManifold 𝓘(ℂ, V(r)) ω X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E}

/-- Jointly smooth log densities give a smooth family of global real functions
by comparing to any fixed positive volume. -/
theorem isSmoothFamilyOn_volumeLogRatio (Ω : E → PositiveVolume r X) (Θ : PositiveVolume r X)
    (h : ∀ t ∈ U, ∀ (e : Chart r X) z, z ∈ e.val.target →
      ContDiffAt ℝ ∞ (fun p : E × V(r) ↦ Real.log ((Ω p.1).density e p.2)) (t,z)) :
    IsSmoothFamilyOn V(r) (fun t x ↦ volumeLogRatio (Ω t) Θ x) U := by
  intro t ht e z hz
  have hs := (h t ht e z hz).sub
    ((volume_log_smooth Θ e hz).comp (t,z) (f := Prod.snd) contDiffAt_snd)
  apply hs.congr_of_eventuallyEq
  filter_upwards [(show ContinuousAt Prod.snd (t,z) from continuousAt_snd).tendsto.eventually
    (e.val.open_target.eventually_mem hz)] with p hp
  exact logDensityDiff_chart (Ω p.1) Θ e hp

namespace IsPositiveForm

variable [T2Space X] {w : ↥(closedForms r X)}

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Total mass in a fixed reference measure. The equality also holds for
infinite mass under the `toReal` and Bochner integral conventions. -/
theorem measureOfVolume_real_univ_eq_integral [SigmaCompactSpace X] (hw : IsPositiveForm w)
    (Ω Θ : PositiveVolume r X) :
    (hw.measureOfVolume Ω).real univ =
      ∫ x, Real.exp (volumeLogRatio Ω Θ x) ∂(hw.measureOfVolume Θ) := by
  have h := hw.measureOfVolume_scaleVolume Θ (volumeLogRatio Ω Θ)
  rw [scaleVolume_logRatio] at h
  rw [Measure.real, h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (volumeLogRatio Ω Θ).contMDiff.continuous.rexp.aestronglyMeasurable]

variable [CompactSpace X]

/-- A nonempty compact fiber has strictly positive finite mass. -/
theorem measureOfVolume_real_univ_pos [Nonempty X] (hw : IsPositiveForm w)
    (Ω : PositiveVolume r X) : 0 < (hw.measureOfVolume Ω).real univ := by
  let : IsFiniteMeasure (hw.measureOfVolume Ω) := hw.measureOfVolume_finite Ω
  let : (hw.measureOfVolume Ω).IsOpenPosMeasure := hw.measureOfVolume_isOpenPosMeasure Ω
  exact measureReal_univ_pos

/-- Smoothness of the mass for a family of volumes on a fixed compact fiber. -/
theorem contDiffOn_measureOfVolume_real_univ (hw : IsPositiveForm w)
    (Ω : E → PositiveVolume r X) (hU : IsOpen U)
    (h : ∀ t ∈ U, ∀ (e : Chart r X) z, z ∈ e.val.target →
      ContDiffAt ℝ ∞ (fun p : E × V(r) ↦ Real.log ((Ω p.1).density e p.2)) (t,z)) :
    ContDiffOn ℝ ∞ (fun t ↦ (hw.measureOfVolume (Ω t)).real univ) U := by
  let : IsFiniteMeasure (hw.measureOfVolume hw.volume) := hw.measureOfVolume_finite _
  have hf : IsSmoothFamilyOn V(r)
      (fun t x ↦ Real.exp (volumeLogRatio (Ω t) hw.volume x)) U :=
    fun t ht e z hz ↦ (isSmoothFamilyOn_volumeLogRatio Ω hw.volume h t ht e z hz).exp
  exact (hf.contDiffOn_integral (hw.measureOfVolume hw.volume) hU).congr
    fun t _ ↦ hw.measureOfVolume_real_univ_eq_integral (Ω t) hw.volume

end IsPositiveForm
end LeanGeometry.Kahler
