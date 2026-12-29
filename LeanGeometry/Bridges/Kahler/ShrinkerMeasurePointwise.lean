module

public import LeanGeometry.Bridges.Kahler.ShrinkerMeasureFamily
public import LeanGeometry.Bridges.Kahler.ShrinkerMeasureAE
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Pointwise identification of the projected coefficient on regular fibers -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Function MeasureTheory IsManifold Matrix
open scoped Manifold ContDiff Topology ENNReal ComplexOrder
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] [T2Space X]
  {w : ↥(closedForms n X)}

/-- Continuity of the Kähler volumes of all actual fibers. The ambient
metric restricts along the derivative of the inclusion in each chart. -/
theorem IsPositiveForm.continuousOn_fiber_volume
    (hw : IsPositiveForm w) (σ : Fin n ≃ Fin d ⊕ Fin r)
    (T : Finset (Fin n)) (hT : T.card = d)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (q : X → V(d))
    (hq : ∀ (g : Chart n X) z, z ∈ g.val.target → ContDiffAt ℂ ω (q ∘ g.val.symm) z)
    [∀ y : E(d), ChartedSpace V(r) {x // q x = (euclideanModelEquiv d).symm y}]
    [∀ y : E(d), IsManifold I(r) ω {x // q x = (euclideanModelEquiv d).symm y}]
    [∀ y : E(d), SigmaCompactSpace {x // q x = (euclideanModelEquiv d).symm y}]
    (A : ∀ y : E(d), Chart r {x // q x = (euclideanModelEquiv d).symm y} →
      OpenPartialHomeomorph X V(n))
    (hA : ∀ y e, IsFiberSlice q ((euclideanModelEquiv d).symm y) P (A y e) e.val)
    (b : ∀ y : E(d), ↥(closedForms r {x // q x = (euclideanModelEquiv d).symm y}))
    (hb : ∀ y, IsPositiveForm (b y))
    (hpull : ∀ y (e : Chart r {x // q x = (euclideanModelEquiv d).symm y}) (g : Chart n X) v,
      v ∈ e.val.target → (e.val.symm v).val ∈ g.val.source →
      ∀ u t, (b y).val e v ![u,t] =
        w.val g (g.val (e.val.symm v).val)
          ![fderiv ℂ (fun z ↦ g.val (e.val.symm z).val) v u,
            fderiv ℂ (fun z ↦ g.val (e.val.symm z).val) v t])
    (z : X → OpenPartialHomeomorph X V(n))
    (hz : ∀ x, x ∈ (z x).source ∧ z x ∈ maximalAtlas I(n) ω X ∧
      ∀ p ∈ (z x).source, (P (z x p)).1 = q p)
    (B : Set E(d)) (hB : IsOpen B)
    (hproper : ∀ K : Set E(d), IsCompact K → K ⊆ B →
      IsCompact ((euclideanModelEquiv d ∘ q) ⁻¹' K)) :
    ContinuousOn (fun y ↦ (hb y).measureOfVolume (hb y).volume univ) B := by
  let Q := ∑ i, ddC n X (smoothProjectionSq q hq i)
  let k := Complex.normSq (LinearMap.det
    ((orderedSplit σ).trans P.symm).toLinearEquiv.toLinearMap)
  let m := horizontalMixedDensity w Q w T
  have hQ (g : Chart n X) (z : V(n)) (hz : z ∈ g.val.target) :
      (metricMatrix Q g z).PosSemidef := by
    rw [show metricMatrix Q g z = _ from metricMatrix_flat_pullback q hq g hz]
    exact posSemidef_conjTranspose_mul_self _
  have hm := hw.horizontalMixedDensity_nonneg Q w hQ hw T
  have hc := continuousOn_lintegral_inducedFiberVolume P q A hA b hb hw.volume z hz
    B hB hproper m hm.1 hm.2
  refine ((ENNReal.continuous_const_mul (ENNReal.ofReal_ne_top :
    ENNReal.ofReal k ≠ ⊤)).comp_continuousOn hc).congr ?_
  intro y _
  let : MeasurableSpace {x // q x = (euclideanModelEquiv d).symm y} := borel _
  have hv := hw.fiber_vertical_measure σ T hT hq (A y) (hA y) (hb y) (hpull y)
  dsimp only at hv ⊢
  rw [hv, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rfl

/-- With compact preimages of compact sets on the base, the coefficient
of the projected mixed measure is 2^d times the metric volume on every
fiber, including the exceptional set of any a.e. disintegration. -/
theorem IsPositiveForm.fiber_volume_of_horizontal_mixed [SigmaCompactSpace X] [Nonempty X]
    (hw : IsPositiveForm w) (σ : Fin n ≃ Fin d ⊕ Fin r)
    (T : Finset (Fin n)) (hT : T.card = d)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (q : X → V(d))
    (hq : ∀ (g : Chart n X) z, z ∈ g.val.target → ContDiffAt ℂ ω (q ∘ g.val.symm) z)
    [∀ y : E(d), ChartedSpace V(r) {x // q x = (euclideanModelEquiv d).symm y}]
    [∀ y : E(d), IsManifold I(r) ω {x // q x = (euclideanModelEquiv d).symm y}]
    [∀ y : E(d), SigmaCompactSpace {x // q x = (euclideanModelEquiv d).symm y}]
    (A : ∀ y : E(d), Chart r {x // q x = (euclideanModelEquiv d).symm y} →
      OpenPartialHomeomorph X V(n))
    (hA : ∀ y e, IsFiberSlice q ((euclideanModelEquiv d).symm y) P (A y e) e.val)
    (b : ∀ y : E(d), ↥(closedForms r {x // q x = (euclideanModelEquiv d).symm y}))
    (hb : ∀ y, IsPositiveForm (b y))
    (hpull : ∀ y (e : Chart r {x // q x = (euclideanModelEquiv d).symm y}) (g : Chart n X) v,
      v ∈ e.val.target → (e.val.symm v).val ∈ g.val.source →
      ∀ u t, (b y).val e v ![u,t] =
        w.val g (g.val (e.val.symm v).val)
          ![fderiv ℂ (fun z ↦ g.val (e.val.symm z).val) v u,
            fderiv ℂ (fun z ↦ g.val (e.val.symm z).val) v t])
    (z : X → OpenPartialHomeomorph X V(n))
    (hz : ∀ x, x ∈ (z x).source ∧ z x ∈ maximalAtlas I(n) ω X ∧
      ∀ p ∈ (z x).source, (P (z x p)).1 = q p)
    (B : Set E(d)) (hB : IsOpen B)
    (hproper : ∀ K : Set E(d), IsCompact K → K ⊆ B →
      IsCompact ((euclideanModelEquiv d ∘ q) ⁻¹' K)) (c : ℝ)
    (hmix : letI : MeasurableSpace X := borel X
      let Q := ∑ i, ddC n X (smoothProjectionSq q hq i)
      ((hw.measureOfVolume hw.volume).withDensity
        (fun x ↦ ENNReal.ofReal (horizontalMixedDensity w Q w T x))).map
          (euclideanModelEquiv d ∘ q) = ENNReal.ofReal c • (MeasureTheory.volume.restrict B)) :
    ∀ y ∈ B, ENNReal.ofReal c = ENNReal.ofReal ((2 : ℝ) ^ d) *
      (hb y).measureOfVolume (hb y).volume univ := by
  have ha := hw.ae_fiber_volume_of_horizontal_mixed σ T hT P q hq A hA b hb hpull z hz B
    hB.measurableSet c hmix
  have hc := hw.continuousOn_fiber_volume σ T hT P q hq A hA b hb hpull z hz B hB hproper
  have he := Measure.eqOn_open_of_ae_eq
    (f := fun _ ↦ ENNReal.ofReal c)
    (g := fun y ↦ ENNReal.ofReal ((2 : ℝ) ^ d) * (hb y).measureOfVolume (hb y).volume univ)
    ha hB continuousOn_const ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_continuousOn hc)
  exact fun _ hy ↦ he hy

end LeanGeometry.Kahler
