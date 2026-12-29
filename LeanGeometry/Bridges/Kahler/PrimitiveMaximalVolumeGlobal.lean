module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeDisintegration
public import LeanGeometry.MeasureTheory.FiberIntegralGluing

/-! # Global disintegration from adapted charts with one fixed splitting -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

/-- Disintegration over all adapted charts, with the same explicit
coefficient for every positive volume and nonnegative measurable weight. -/
theorem fiber_disintegration_of_map_volume {n m r : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace V(n) X] [IsManifold I(n) ω X]
    [T2Space X] [SigmaCompactSpace X] [Nonempty X]
    (P : V(n) ≃L[ℂ] (V(m) × V(r))) (q : X → V(m))
    (hqmeas : @Measurable X V(m) (borel X) _ q)
    [∀ y : E(m), ChartedSpace V(r) {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), IsManifold I(r) ω {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), T2Space {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), SigmaCompactSpace {x // q x = (euclideanModelEquiv m).symm y}]
    (A : ∀ y : E(m), Chart r {x // q x = (euclideanModelEquiv m).symm y} →
      OpenPartialHomeomorph X V(n))
    (hA : ∀ y e, IsFiberSlice q ((euclideanModelEquiv m).symm y) P (A y e) e.val)
    (w : ↥(closedForms n X)) (hw : IsPositiveForm w)
    (wf : ∀ y : E(m), ↥(closedForms r {x // q x = (euclideanModelEquiv m).symm y}))
    (hwf : ∀ y, IsPositiveForm (wf y))
    (z : X → OpenPartialHomeomorph X V(n))
    (hz : ∀ x, x ∈ (z x).source ∧ z x ∈ maximalAtlas I(n) ω X ∧
      ∀ p ∈ (z x).source, (P (z x p)).1 = q p)
    {k : ℝ} (hk : 0 < k)
    (hmap : (volume : Measure E(n)).map (euclideanSplit P) =
      ENNReal.ofReal k • ((volume : Measure E(m)).prod (volume : Measure E(r)))) :
    ∀ (Ω : PositiveVolume n X) (ρ : X → ℝ≥0∞),
      @Measurable X ℝ≥0∞ (borel X) _ ρ →
      letI : MeasurableSpace X := borel X
      let μf := fun y : E(m) ↦ (hwf y).measureOfVolume (inducedFiberVolume Ω (A y) (hA y))
      let D := fun y : E(m) ↦ ENNReal.ofReal (k * 2 ^ n / 2 ^ r) * ∫⁻ x, ρ x.val ∂μf y
      AEMeasurable D (volume : Measure E(m)) ∧
        ((hw.measureOfVolume Ω).withDensity ρ).map
          (fun x ↦ euclideanModelEquiv m (q x)) = (volume : Measure E(m)).withDensity D := by
  let C := k * 2 ^ n / 2 ^ r
  have hlocal := local_fiber_disintegration_of_map_volume P q hqmeas A hA w hw wf hwf hk hmap
  intro Ω ρ hρ
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact V(n) X
  have : LindelofSpace X := inferInstance
  let : ∀ y : E(m), MeasurableSpace {x // q x = (euclideanModelEquiv m).symm y} :=
    fun _ ↦ borel _
  let : ∀ y : E(m), BorelSpace {x // q x = (euclideanModelEquiv m).symm y} :=
    fun _ ↦ ⟨rfl⟩
  let Q : X → E(m) := fun x ↦ euclideanModelEquiv m (q x)
  have hQ : Measurable Q := (euclideanModelEquiv m).continuous.measurable.comp hqmeas
  let μf := fun y : E(m) ↦ (hwf y).measureOfVolume (inducedFiberVolume Ω (A y) (hA y))
  have hj : ∀ y : E(m), Measurable (Subtype.val : {x // q x = (euclideanModelEquiv m).symm y} → X) :=
    fun _ ↦ continuous_subtype_val.measurable
  let x₀ : X := Classical.choice ‹Nonempty X›
  apply LeanGeometry.map_eq_withDensity_of_local_fiber_integral hQ hj μf
    (fun _ x ↦ ρ x.val) (fun _ ↦ ENNReal.ofReal C)
  intro x
  refine ⟨(z x).source,(z x).open_source,(hz x).1,?_⟩
  intro S hSz hS
  have hl := hlocal (z x) (hz x).2.1 (hz x).2.2 x₀ Ω S ρ hS hSz hρ
  exact hl

/-- A holomorphic projection with one common splitting disintegrates its
weighted positive volume into the actual induced fiber measures. -/
theorem exists_fiber_disintegration {n m r : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace V(n) X] [IsManifold I(n) ω X]
    [T2Space X] [SigmaCompactSpace X] [Nonempty X]
    (P : V(n) ≃L[ℂ] (V(m) × V(r))) (q : X → V(m))
    (hqmeas : @Measurable X V(m) (borel X) _ q)
    [∀ y : E(m), ChartedSpace V(r) {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), IsManifold I(r) ω {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), T2Space {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), SigmaCompactSpace {x // q x = (euclideanModelEquiv m).symm y}]
    (A : ∀ y : E(m), Chart r {x // q x = (euclideanModelEquiv m).symm y} →
      OpenPartialHomeomorph X V(n))
    (hA : ∀ y e, IsFiberSlice q ((euclideanModelEquiv m).symm y) P (A y e) e.val)
    (w : ↥(closedForms n X)) (hw : IsPositiveForm w)
    (wf : ∀ y : E(m), ↥(closedForms r {x // q x = (euclideanModelEquiv m).symm y}))
    (hwf : ∀ y, IsPositiveForm (wf y))
    (z : X → OpenPartialHomeomorph X V(n))
    (hz : ∀ x, x ∈ (z x).source ∧ z x ∈ maximalAtlas I(n) ω X ∧
      ∀ p ∈ (z x).source, (P (z x p)).1 = q p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : PositiveVolume n X) (ρ : X → ℝ≥0∞),
      @Measurable X ℝ≥0∞ (borel X) _ ρ →
      letI : MeasurableSpace X := borel X
      let μf := fun y : E(m) ↦ (hwf y).measureOfVolume (inducedFiberVolume Ω (A y) (hA y))
      let D := fun y : E(m) ↦ ENNReal.ofReal C * ∫⁻ x, ρ x.val ∂μf y
      AEMeasurable D (volume : Measure E(m)) ∧
        ((hw.measureOfVolume Ω).withDensity ρ).map
          (fun x ↦ euclideanModelEquiv m (q x)) = (volume : Measure E(m)).withDensity D := by
  obtain ⟨k, hk, hmap⟩ := euclideanSplit_map_volume P
  exact ⟨k * 2 ^ n / 2 ^ r, div_pos (mul_pos hk (pow_pos zero_lt_two n))
    (pow_pos zero_lt_two r),
    fiber_disintegration_of_map_volume P q hqmeas A hA w hw wf hwf z hz hk hmap⟩

end LeanGeometry.Kahler
