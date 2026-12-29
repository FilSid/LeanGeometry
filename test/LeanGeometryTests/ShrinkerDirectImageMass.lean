module

import LeanGeometry.Bridges.Kahler.DirectImageMass
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Set MeasureTheory
open scoped Manifold ContDiff

local notation "V(" m ")" => (Fin m → ℂ)
variable {r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(r) X]
    [IsManifold 𝓘(ℂ, V(r)) ω X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E}

example (Ω : E → PositiveVolume r X) (Θ : PositiveVolume r X)
    (h : ∀ t ∈ U, ∀ (e : Chart r X) z, z ∈ e.val.target →
      ContDiffAt ℝ ∞ (fun p : E × V(r) ↦ Real.log ((Ω p.1).density e p.2)) (t,z)) :
    IsSmoothFamilyOn V(r) (fun t x ↦ volumeLogRatio (Ω t) Θ x) U :=
  isSmoothFamilyOn_volumeLogRatio Ω Θ h

variable [T2Space X] {w : ↥(closedForms r X)}

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example [SigmaCompactSpace X] (hw : IsPositiveForm w) (Ω Θ : PositiveVolume r X) :
    (hw.measureOfVolume Ω).real univ =
      ∫ x, Real.exp (volumeLogRatio Ω Θ x) ∂(hw.measureOfVolume Θ) :=
  hw.measureOfVolume_real_univ_eq_integral Ω Θ

variable [CompactSpace X]

example [Nonempty X] (hw : IsPositiveForm w)
    (Ω : PositiveVolume r X) : 0 < (hw.measureOfVolume Ω).real univ :=
  hw.measureOfVolume_real_univ_pos Ω

example (hw : IsPositiveForm w)
    (Ω : E → PositiveVolume r X) (hU : IsOpen U)
    (h : ∀ t ∈ U, ∀ (e : Chart r X) z, z ∈ e.val.target →
      ContDiffAt ℝ ∞ (fun p : E × V(r) ↦ Real.log ((Ω p.1).density e p.2)) (t,z)) :
    ContDiffOn ℝ ∞ (fun t ↦ (hw.measureOfVolume (Ω t)).real univ) U :=
  hw.contDiffOn_measureOfVolume_real_univ Ω hU h

assert_no_sorry LeanGeometry.Kahler.isSmoothFamilyOn_volumeLogRatio
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.measureOfVolume_real_univ_eq_integral
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.measureOfVolume_real_univ_pos
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.contDiffOn_measureOfVolume_real_univ
