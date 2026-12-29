module

import LeanGeometry.Bridges.Kahler.FiberVarianceOpenMassFamily
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Complex Set MeasureTheory TopologicalSpace
open scoped ContDiff Manifold ENNReal

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

example {m : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y} (honto : Function.Surjective π)
    (g : OpenPartialHomeomorph Y V(m)) (B : Set E(m)) (U : Opens X)
    (hB : ∀ y ∈ B, (euclideanModelEquiv m).symm y ∈ g.target)
    (hU : ∀ x, x ∈ U ↔ π x ∈ g.source ∧ euclideanModelEquiv m (g (π x)) ∈ B)
    (y : E(m)) : Nonempty {x : U // g (π x.val) = (euclideanModelEquiv m).symm y} ↔ y ∈ B :=
  nonempty_regular_open_fiber_iff honto g B U hB hU y

variable {n m d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

private local instance {U : Opens X} {q : U → V(m)} {z : V(m)} :
    MeasurableSpace {p : U // q p = z} := borel _

example (hs : IsKahlerRicciShrinker w φ a)
    (U : Opens X) [Nonempty U] (q : U → V(m)) (B : Set E(m)) {P : V(n) ≃L[ℂ] (V(m) × V(d))}
    (c : ∀ y : E(m), ChartedSpace V(d) {p // q p = (euclideanModelEquiv m).symm y})
    (A : ∀ y, letI := c y
      Chart d {p // q p = (euclideanModelEquiv m).symm y} → OpenPartialHomeomorph U V(n))
    (hFam : ∀ y, letI := c y
      IsManifold I(d) ω {p // q p = (euclideanModelEquiv m).symm y} ∧
      CompactSpace {p // q p = (euclideanModelEquiv m).symm y} ∧
      PreconnectedSpace {p // q p = (euclideanModelEquiv m).symm y} ∧
      ∀ e, IsFiberSlice q ((euclideanModelEquiv m).symm y) P (A y e) e.val)
    (hNonempty : ∀ y, Nonempty {p // q p = (euclideanModelEquiv m).symm y} ↔ y ∈ B)
    (μ : ∀ y : E(m), @Measure {p // q p = (euclideanModelEquiv m).symm y} (borel _))
    (hμ : ∀ y, letI := c y
      letI := (hFam y).1
      letI := (hFam y).2.1
      letI := (hFam y).2.2.1
      let hA := (hFam y).2.2.2
      μ y = (hs.openFiberMetric_positive U (A y) hA).measureOfVolume
        (inducedFiberVolume (positive_restrictClosed hs.positive U).volume (A y) hA))
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn φ (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (hR : ∀ (g : Chart n X) z, z ∈ g.val.target →
      ∀ v, 0 ≤ hs.positive.ricci.val g z ![v, I • v]) (C : ℝ) (hC : 0 < C) :
    let ρ (t : ℝ) := hs.positive.scalarTransport Φ (a * d) t
    let M (t : ℝ) (y : E(m)) := C * ∫ x, ρ t x.val.val ∂(μ y)
    ∀ y, ConcaveOn ℝ (Ici 0) (fun t ↦ Real.log (M t y)) ∧ ∀ t,
      Integrable (fun x ↦ ρ t x.val.val) (μ y) ∧ 0 ≤ M t y ∧
        (y ∈ B → 0 < M t y) ∧ (y ∉ B → M t y = 0) ∧
        ENNReal.ofReal C * (∫⁻ x, ENNReal.ofReal (ρ t x.val.val) ∂(μ y)) = ENNReal.ofReal (M t y) :=
  hs.scalarTransport_open_fiber_family_mass U q B c A hFam hNonempty μ hμ Φ hγ hreg hR C hC

assert_no_sorry LeanGeometry.Kahler.nonempty_regular_open_fiber_iff
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.scalarTransport_open_fiber_family_mass
