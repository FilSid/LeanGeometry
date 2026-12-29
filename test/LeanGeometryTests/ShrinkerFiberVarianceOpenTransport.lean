module

import LeanGeometry.Bridges.Kahler.FiberVarianceOpenTransport
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Complex Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
    [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

private local instance {U : Opens X} {q : U → Y} {y : Y} :
    MeasurableSpace {p : U // q p = y} := borel _

private local instance {U : Opens X} {q : U → Y} {y : Y} :
    BorelSpace {p : U // q p = y} := ⟨rfl⟩

example (hs : IsKahlerRicciShrinker w φ a)
    (U : Opens X) [hU : Nonempty U] {q : U → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
    [ChartedSpace V(d) {p // q p = y}] [IsManifold I(d) ω {p // q p = y}]
    [CompactSpace {p // q p = y}] [PreconnectedSpace {p // q p = y}]
    (A : Chart d {p // q p = y} → OpenPartialHomeomorph U V(n))
    (hA : ∀ e, IsFiberSlice q y P (A e) e.val)
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn φ (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (hR : ∀ (g : Chart n X) z, z ∈ g.val.target →
      ∀ v, 0 ≤ hs.positive.ricci.val g z ![v, I • v]) (t : ℝ) :
    let hw := hs.openFiberMetric_positive U A hA
    let Ω := inducedFiberVolume (positive_restrictClosed hs.positive U).volume A hA
    let μ := hw.measureOfVolume Ω
    let ρ (x : {p // q p = y}) := hs.positive.scalarTransport Φ (a * d) t x.val.val
    let S (x : {p // q p = y}) := hs.positive.scalar (Φ t x.val.val) - a * d
    let R (x : {p // q p = y}) :=
      let z := Φ t x.val.val
      let g := achart V(n) z
      let Q := hs.positive.chartGradient φ g (g.val z)
      hs.positive.ricci.val g (g.val z) ![Q, I • Q]
    let s := (∫ x, S x * ρ x ∂μ) / (∫ x, ρ x ∂μ)
    2 * (∫ x, (S x - s) ^ 2 * ρ x ∂μ) ≤ ∫ x, R x * ρ x ∂μ :=
  hs.variance_le_scalarTransport_open_fiber U A hA Φ hγ hreg hR t

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.variance_le_scalarTransport_open_fiber
