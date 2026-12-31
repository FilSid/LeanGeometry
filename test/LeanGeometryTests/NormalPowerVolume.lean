module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchModel
import LeanGeometry.Geometry.Complex.NormalPowerVolume
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler MeasureTheory Set MulAction KAWA
open scoped Manifold ContDiff Topology ENNReal

example {k : ℕ} (hk : 0 < k) :
    (volume.withDensity (fun z : ℂ ↦ ENNReal.ofReal (‖(k : ℂ) * z ^ (k - 1)‖ ^ 2))).map
      (fun z ↦ z ^ k) = (k : ℝ≥0∞) • volume :=
  map_complex_pow_withDensity hk

example {F : Type*} [MeasurableSpace F] (ν : Measure F) [SFinite ν] {k : ℕ} (hk : 0 < k) :
    ((volume.prod ν).withDensity (fun p : ℂ × F ↦
      ENNReal.ofReal (‖(k : ℂ) * p.1 ^ (k - 1)‖ ^ 2))).map (normalPowerMap k) =
        (k : ℝ≥0∞) • (volume.prod ν) :=
  map_normalPowerMap_withDensity ν hk

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (t : ℝ) (x : hw.circleLevel u hgen t)

variable (C : hw.CircleQuotientChart u hgen t x) (D : Submodule ℂ (Fin (n - 1) → ℂ))
local notation "r" => (Nat.card (linearFixingSubgroup C.ρ D))

-- Invariance gives the entire fiber over each point of the actual power chart.
example (P : C.BranchPowerChart D) (ν : Measure D) [SFinite ν] :
    (((volume.prod ν).withDensity (fun p : ℂ × D ↦
      ENNReal.ofReal
        (‖LinearMap.det (fderiv ℂ (P.B.powerMap ∘ P.B.e.symm) p).toLinearMap‖ ^ 2))).restrict
        (P.B.e '' P.U)).map (P.B.powerMap ∘ P.B.e.symm) =
      (r : ℝ≥0∞) • (volume.prod ν).restrict (P.B.powerMap '' P.U) := by
  let := C.finite
  have he : P.B.powerMap ∘ P.B.e.symm = normalPowerMap r := by
    funext p
    simp only [Function.comp_apply, ReflectionCoordinates.powerMap,
      ContinuousLinearEquiv.apply_symm_apply, normalPowerMap]
  have hs : (normalPowerMap r) ⁻¹' (P.B.powerMap '' P.U) = P.B.e '' P.U := by
    rw [← he]
    ext p
    constructor
    · rintro ⟨z, hz, h⟩
      obtain ⟨g, hg⟩ := (P.B.powerMap_eq_iff z (P.B.e.symm p)).mp h
      exact ⟨P.B.e.symm p, hg ▸ P.invariant g z hz, P.B.e.apply_symm_apply p⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, by rw [Function.comp_apply, P.B.e.symm_apply_apply]⟩
  have hm : Measurable (normalPowerMap (F := D) r) := by
    unfold normalPowerMap
    fun_prop
  simp only [he, det_fderiv_normalPowerMap]
  rw [← hs, ← Measure.restrict_map hm P.isOpen_target.measurableSet,
    map_normalPowerMap_withDensity ν Nat.card_pos, Measure.restrict_smul]

assert_no_sorry LeanGeometry.map_complex_pow_withDensity
assert_no_sorry LeanGeometry.map_normalPowerMap_withDensity
