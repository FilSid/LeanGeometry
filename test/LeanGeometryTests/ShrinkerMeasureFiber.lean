module

import LeanGeometry.Bridges.Kahler.ShrinkerMeasureFiber
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Filter Function IsManifold Matrix MeasureTheory
open scoped ContDiff Manifold Topology ComplexOrder ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] {q : X → V(d)} {y : V(d)}
  {P : V(n) ≃L[ℂ] (V(d) × V(r))} {w : ↥(closedForms n X)}
  [ChartedSpace V(r) {p // q p = y}]
  {b : ↥(closedForms r {p // q p = y})}

example (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (T : Finset (Fin n)) (hT : T.card = d)
    (hq : ∀ (g : Chart n X) z, z ∈ g.val.target → ContDiffAt ℂ ω (q ∘ g.val.symm) z)
    (A : Chart r {p // q p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice q y P (A e) e.val)
    (hb : IsPositiveForm b) (e : Chart r {p // q p = y}) {v : V(r)} (hv : v ∈ e.val.target)
    (g : Chart n X) (hg : (e.val.symm v).val ∈ g.val.source)
    (hpull : ∀ u t, b.val e v ![u,t] =
      w.val g (g.val (e.val.symm v).val)
        ![fderiv ℂ (fun z ↦ g.val (e.val.symm z).val) v u,
          fderiv ℂ (fun z ↦ g.val (e.val.symm z).val) v t]) :
    let k := Complex.normSq (LinearMap.det
      ((orderedSplit σ).trans P.symm).toLinearEquiv.toLinearMap)
    let Q := ∑ i, ddC n X (smoothProjectionSq q hq i)
    hb.volume.density e v =
      k * horizontalMixedDensity w Q w T (e.val.symm v).val *
        (inducedFiberVolume hw.volume A hA).density e v :=
  hw.fiber_vertical_density σ T hT hq A hA hb e hv g hg hpull

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fiber_vertical_density

example
    [IsManifold I(r) ω {p // q p = y}] [T2Space {p // q p = y}]
    [SigmaCompactSpace {p // q p = y}] (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (T : Finset (Fin n)) (hT : T.card = d)
    (hq : ∀ (g : Chart n X) z, z ∈ g.val.target → ContDiffAt ℂ ω (q ∘ g.val.symm) z)
    (A : Chart r {p // q p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice q y P (A e) e.val)
    (hb : IsPositiveForm b)
    (hpull : ∀ (e : Chart r {p // q p = y}) (g : Chart n X) v,
      v ∈ e.val.target → (e.val.symm v).val ∈ g.val.source →
      ∀ u t, b.val e v ![u,t] =
        w.val g (g.val (e.val.symm v).val)
          ![fderiv ℂ (fun z ↦ g.val (e.val.symm z).val) v u,
            fderiv ℂ (fun z ↦ g.val (e.val.symm z).val) v t]) :
    letI : MeasurableSpace {p // q p = y} := borel _
    let k := Complex.normSq (LinearMap.det
      ((orderedSplit σ).trans P.symm).toLinearEquiv.toLinearMap)
    let Q := ∑ i, ddC n X (smoothProjectionSq q hq i)
    hb.measureOfVolume hb.volume =
      ENNReal.ofReal k • (hb.measureOfVolume (inducedFiberVolume hw.volume A hA)).withDensity
        (fun x ↦ ENNReal.ofReal (horizontalMixedDensity w Q w T x.val)) :=
  hw.fiber_vertical_measure σ T hT hq A hA hb hpull

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fiber_vertical_measure
