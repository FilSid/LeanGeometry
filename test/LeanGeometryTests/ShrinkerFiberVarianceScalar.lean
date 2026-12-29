module

import LeanGeometry.Bridges.Kahler.FiberVarianceScalar
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Complex Matrix MeasureTheory Set
open scoped ContDiff Manifold ComplexConjugate

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

section Pullback

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace V(d) Z]
    [IsManifold I(d) ω Z] [CompactSpace Z] [T2Space Z] [PreconnectedSpace Z]
    {W : ↥(closedForms d Z)}

private local instance : MeasurableSpace Z := borel Z

example (hs : IsKahlerRicciShrinker w φ a)
    (hw : IsPositiveForm W) (Ω : PositiveVolume d Z) {j : Z → X}
    (hj : ContMDiff I(d) I(n) ω j) (b : ℝ)
    (hR : ∀ (g : Chart n X) z, z ∈ g.val.target →
      ∀ v, 0 ≤ hs.positive.ricci.val g z ![v, I • v])
    (hRic : ∀ x : Z, let e := achart V(d) x
      let g := achart V(n) (j x)
      let D := fderiv ℂ (fun t ↦ g.val (j (e.val.symm t))) (e.val x)
      ∀ u v : V(d), (ricciVolume Ω).val e (e.val x) ![u,v] =
        hs.positive.ricci.val g (g.val (j x)) ![D u,D v]) :
    let μ := hw.measureOfVolume Ω
    let S (x : Z) := hs.positive.scalar (j x) - b
    let R (x : Z) :=
      let g := achart V(n) (j x)
      let Q := hs.positive.chartGradient φ g (g.val (j x))
      hs.positive.ricci.val g (g.val (j x)) ![Q, I • Q]
    (∫ x, (S x - (∫ y, S y ∂μ) / μ.real univ) ^ 2 ∂μ) ≤ (1 / 2) * ∫ x, R x ∂μ :=
  hs.variance_le_scalar_pullback hw Ω hj b hR hRic

end Pullback

section Fiber

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(m) Y]
    {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
variable [ChartedSpace V(d) {p // f p = y}] [IsManifold I(d) ω {p // f p = y}]
    [CompactSpace {p // f p = y}] [PreconnectedSpace {p // f p = y}]

private local instance : MeasurableSpace {p : X // f p = y} := borel _

example (hs : IsKahlerRicciShrinker w φ a)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val) (b : ℝ)
    (hR : ∀ (g : Chart n X) z, z ∈ g.val.target →
      ∀ v, 0 ≤ hs.positive.ricci.val g z ![v, I • v]) :
    let hw := shrinker_fiberMetric_positive hs A hA
    let Ω := inducedFiberVolume hs.positive.volume A hA
    let μ := hw.measureOfVolume Ω
    let S (x : {p // f p = y}) := hs.positive.scalar x.val - b
    let R (x : {p // f p = y}) :=
      let g := achart V(n) x.val
      let Q := hs.positive.chartGradient φ g (g.val x.val)
      hs.positive.ricci.val g (g.val x.val) ![Q, I • Q]
    (∫ x, (S x - (∫ y, S y ∂μ) / μ.real univ) ^ 2 ∂μ) ≤ (1 / 2) * ∫ x, R x ∂μ :=
  hs.variance_le_scalar_fiber A hA b hR

end Fiber

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.variance_le_scalar_pullback
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.variance_le_scalar_fiber
