module

import LeanGeometry.Bridges.Kahler.FiberVarianceOpenMass
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Complex Set MeasureTheory TopologicalSpace
open scoped ContDiff Manifold ENNReal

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
    (U : Opens X) [Nonempty U] {q : U → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
    [ChartedSpace V(d) {p // q p = y}] [IsManifold I(d) ω {p // q p = y}]
    [CompactSpace {p // q p = y}] [PreconnectedSpace {p // q p = y}]
    (A : Chart d {p // q p = y} → OpenPartialHomeomorph U V(n))
    (hA : ∀ e, IsFiberSlice q y P (A e) e.val)
    {wF : ↥(closedForms d {p // q p = y})} (hw : IsPositiveForm wF)
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn φ (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (hR : ∀ (g : Chart n X) z, z ∈ g.val.target →
      ∀ v, 0 ≤ hs.positive.ricci.val g z ![v, I • v]) (C : ℝ) (hC : 0 < C) :
    let Ω := inducedFiberVolume (positive_restrictClosed hs.positive U).volume A hA
    let μ := hw.measureOfVolume Ω
    let ρ (t : ℝ) (x : {p // q p = y}) := hs.positive.scalarTransport Φ (a * d) t x.val.val
    let M (t : ℝ) := C * ∫ x, ρ t x ∂μ
    ConcaveOn ℝ (Ici 0) (fun t ↦ Real.log (M t)) ∧ ∀ t,
      Integrable (ρ t) μ ∧ 0 ≤ M t ∧
        (Nonempty {p // q p = y} → 0 < M t) ∧ (IsEmpty {p // q p = y} → M t = 0) ∧
        ENNReal.ofReal C * (∫⁻ x, ENNReal.ofReal (ρ t x) ∂μ) = ENNReal.ofReal (M t) :=
  hs.scalarTransport_open_fiber_mass U A hA hw Φ hγ hreg hR C hC

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.scalarTransport_open_fiber_mass
