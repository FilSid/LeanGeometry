module

import LeanGeometry.Bridges.Kahler.FiberVarianceTransport
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Complex Set MeasureTheory
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
    [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
    {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
    [ChartedSpace V(d) {p // f p = y}] [IsManifold I(d) ω {p // f p = y}]
    [CompactSpace {p // f p = y}] [PreconnectedSpace {p // f p = y}]

private local instance : MeasurableSpace {p : X // f p = y} := borel _

example (hs : IsKahlerRicciShrinker w φ a)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn φ (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (hR : ∀ (g : Chart n X) z, z ∈ g.val.target →
      ∀ v, 0 ≤ hs.positive.ricci.val g z ![v, I • v]) (t : ℝ) :
    let hw := shrinker_fiberMetric_positive hs A hA
    let Ω := inducedFiberVolume hs.positive.volume A hA
    let μ := hw.measureOfVolume Ω
    let ρ (x : {p // f p = y}) := hs.positive.scalarTransport Φ (a * d) t x.val
    let S (x : {p // f p = y}) := hs.positive.scalar (Φ t x.val) - a * d
    let R (x : {p // f p = y}) :=
      let z := Φ t x.val
      let g := achart V(n) z
      let Q := hs.positive.chartGradient φ g (g.val z)
      hs.positive.ricci.val g (g.val z) ![Q, I • Q]
    let s := (∫ x, S x * ρ x ∂μ) / (∫ x, ρ x ∂μ)
    2 * (∫ x, (S x - s) ^ 2 * ρ x ∂μ) ≤ ∫ x, R x * ρ x ∂μ :=
  hs.variance_le_scalarTransport_fiber A hA Φ hγ hreg hR t

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.variance_le_scalarTransport_fiber
