module

public import LeanGeometry.Bridges.Kahler.RotatedGradientVolume
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Pointwise rotation invariance of the projected density

A continuous density with respect to a reference measure positive on
nonempty open sets is determined everywhere by its measure. The real
weights give unitary rotations of Euclidean complex space, so the
reference volume and the projected volume are both invariant.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.MeasurePreserving

/-- A homeomorphism preserving the reference measure and its weighting
by a continuous density preserves the density pointwise. -/
theorem comp_eq_of_withDensity {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] [ν.IsOpenPosMeasure]
    (L : Y ≃ₜ Y) (hL : MeasurePreserving L ν ν) {ρ : Y → ℝ≥0∞} (hρ : Continuous ρ)
    (h : MeasurePreserving L (ν.withDensity ρ) (ν.withDensity ρ)) :
    ρ ∘ L = ρ := by
  have hρL := hρ.comp L.symm.continuous
  have hwd : ν.withDensity (ρ ∘ L.symm) = ν.withDensity ρ := by
    ext s hs
    rw [withDensity_apply _ hs, ← h.measure_preimage hs.nullMeasurableSet,
      withDensity_apply _ (hL.measurable hs)]
    simpa only [Function.comp_apply, L.symm_apply_apply] using
      (hL.setLIntegral_comp_preimage hs hρL.measurable).symm
  have he := Measure.eq_of_ae_eq ((withDensity_eq_iff_of_sigmaFinite hρL.measurable.aemeasurable
    hρ.measurable.aemeasurable).mp hwd) hρL hρ
  funext y
  simpa only [Function.comp_apply, L.symm_apply_apply] using (congrFun he (L y)).symm

end MeasureTheory.MeasurePreserving

namespace LeanGeometry.Kahler

open KAWA Complex
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
local notation "E(" n ")" => EuclideanSpace ℂ (Fin n)

variable {d : ℕ}

/-- The imaginary-weight diagonal flow written on Euclidean complex space. -/
@[expose] noncomputable def euclideanRotationFlow (a : Fin d → ℝ) : Flow ℝ E(d) := by
  let e := euclideanModelEquiv d
  let Ψ := diagonalFlow (fun j ↦ Complex.I * (a j : ℂ))
  exact {
    toFun := fun t y ↦ e (Ψ t (e.symm y))
    cont' := e.continuous.comp (Ψ.continuous continuous_fst (e.symm.continuous.comp continuous_snd))
    map_add' := fun t s y ↦ by rw [Ψ.map_add, e.symm_apply_apply]
    map_zero' := fun y ↦ by rw [Ψ.map_zero_apply, e.apply_symm_apply] }

/-- The Pi-coordinate representation of the Euclidean rotation flow. -/
theorem euclideanRotationFlow_apply (a : Fin d → ℝ) (t : ℝ) (y : E(d)) :
    euclideanRotationFlow a t y =
      euclideanModelEquiv d (diagonalFlow (fun j ↦ Complex.I * (a j : ℂ)) t
        ((euclideanModelEquiv d).symm y)) :=
  rfl

/-- The imaginary-weight diagonal rotations preserve Euclidean volume. -/
theorem measurePreserving_euclideanRotationFlow (a : Fin d → ℝ) (t : ℝ) :
    MeasurePreserving (euclideanRotationFlow a t) volume volume := by
  let T : E(d) ≃ₗᵢ[ℝ] E(d) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun j ↦ rotation (Circle.exp (a j * t))
  have hT : ⇑T = euclideanRotationFlow a t := by
    funext y
    ext j
    change Complex.exp (((a j * t : ℝ) : ℂ) * Complex.I) * y j =
      Complex.exp (Complex.I * (a j : ℂ) * (t : ℂ)) * y j
    rw [Complex.ofReal_mul, mul_comm _ Complex.I, mul_assoc]
  rw [← hT]
  exact T.measurePreserving

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

/-- The projected Kähler volume in Euclidean coordinates is preserved
by the Euclidean rotation associated with the real coordinate weights. -/
theorem IsPositiveForm.measurePreserving_euclideanRotationFlow_map_volume (hw : IsPositiveForm w)
    (f : FunR) (hp : IsProperMap f)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    {Z : X → V(d)} (hh : ContMDiff I(n) I(d) ω Z) (a : Fin d → ℝ)
    (hwgt : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient f e z) i = (a i : ℂ) * Z (e.val.symm z) i)
    (t : ℝ) :
    letI : MeasurableSpace X := borel X
    let μ := (hw.measureOfVolume hw.volume).map (euclideanModelEquiv d ∘ Z)
    MeasurePreserving (euclideanRotationFlow a t) μ μ := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let e := euclideanModelEquiv d
  let μ := hw.measureOfVolume hw.volume
  have he : MeasurePreserving e (μ.map Z) (μ.map (e ∘ Z)) :=
    ⟨e.continuous.measurable, Measure.map_map e.continuous.measurable hh.continuous.measurable⟩
  exact he.of_semiconj
    (hw.measurePreserving_diagonalFlow_map_volume f hp ha hh (fun j ↦ (a j : ℂ)) hwgt t)
    (fun y ↦ by rw [euclideanRotationFlow_apply, e.symm_apply_apply])
    ((euclideanRotationFlow a).continuous_toFun t).measurable

/-- The continuous nonnegative density of the projected Kähler volume
with respect to Euclidean volume is constant along the rotated flow. -/
theorem IsPositiveForm.comp_euclideanRotationFlow_eq_of_map_volume (hw : IsPositiveForm w)
    (f : FunR) (hp : IsProperMap f)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    {Z : X → V(d)} (hh : ContMDiff I(n) I(d) ω Z) (a : Fin d → ℝ)
    (hwgt : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient f e z) i = (a i : ℂ) * Z (e.val.symm z) i)
    {m : E(d) → ℝ} (hm : Continuous m) (hm₀ : ∀ y, 0 ≤ m y)
    (hρ : letI : MeasurableSpace X := borel X
      (hw.measureOfVolume hw.volume).map (euclideanModelEquiv d ∘ Z) =
        MeasureTheory.volume.withDensity (ENNReal.ofReal ∘ m)) :
    ∀ t y, m (euclideanRotationFlow a t y) = m y := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  intro t y
  let L := (euclideanRotationFlow a).toHomeomorph t
  have hV : MeasurePreserving L MeasureTheory.volume MeasureTheory.volume :=
    measurePreserving_euclideanRotationFlow a t
  let μ := (hw.measureOfVolume hw.volume).map (euclideanModelEquiv d ∘ Z)
  have hW : MeasurePreserving L μ μ :=
    hw.measurePreserving_euclideanRotationFlow_map_volume f hp ha hh a hwgt t
  change μ = _ at hρ
  rw [hρ] at hW
  have h := congrFun (MeasurePreserving.comp_eq_of_withDensity L hV
    (ENNReal.continuous_ofReal.comp hm) hW) y
  change ENNReal.ofReal (m (euclideanRotationFlow a t y)) = ENNReal.ofReal (m y) at h
  have hr := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_ofReal (hm₀ _), ENNReal.toReal_ofReal (hm₀ _)] at hr

end LeanGeometry.Kahler
