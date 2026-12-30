module

import LeanGeometry.Bridges.Kahler.ShrinkerFixedComponent
import LeanGeometry.Topology.FixedComponentMinimum
import LeanGeometry.Topology.OrbitCovering
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler KAWA Set
open scoped Manifold ContDiff

example {G X : Type*} [TopologicalSpace X] [T2Space X] [SMul G X] [ContinuousConstSMul G X]
    (f : X → ℝ) (hf : Continuous f) (hc : ∀ c, IsCompact {z | f z ≤ c})
    (g : G) (x : X) (hx : g • x = x)
    (hcurve : ∀ y : X, g • y = y → ∃ (U : Set ℝ) (γ : ℝ → X) (d : ℝ),
      IsOpen U ∧ IsPreconnected U ∧ 0 ∈ U ∧ γ 0 = y ∧ ContinuousOn γ U ∧
      (∀ t ∈ U, g • γ t = γ t) ∧ HasDerivAt (f ∘ γ) d 0 ∧
      (d = 0 → ∀ a : G, a • y = y)) :
    ∃ z ∈ connectedComponentIn {w : X | g • w = w} x, ∀ a : G, a • z = z :=
  exists_fixedPoint_mem_connectedComponentIn_of_hasDerivAt f hf hc g x hx hcurve

assert_no_sorry LeanGeometry.exists_fixedPoint_mem_connectedComponentIn_of_hasDerivAt

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hhol : ∀ a : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (fun y : X ↦ a • y))
    (hgen : ∀ (y : X) (e : Chart n X), y ∈ e.val.source →
      HasDerivAt (fun t ↦ e.val (Circle.exp t • y)) (Complex.I • hw.chartGradient f e (e.val y)) 0)

include hhol hgen

example (hc : ∀ c, IsCompact {z | f z ≤ c}) (g : Circle) (x : X) (hx : g • x = x) :
    ∃ z ∈ connectedComponentIn {w : X | g • w = w} x, ∀ a : Circle, a • z = z :=
  hw.exists_fixedPoint_mem_connectedComponentIn_of_circle f hhol hgen hc g x hx

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_fixedPoint_mem_connectedComponentIn_of_circle

-- Every stabilizer element fixes every lift, including shorter orbit periods.
example (hf : IsProperMap f) (hb : BddBelow (range f))
    {D E : Type*} [Group D] [TopologicalSpace E] [MulAction D E]
    [MulAction Circle E] [ContinuousSMul Circle E] {p : E →[Circle] X}
    (hp : IsQuotientCoveringMap p D) (g : Circle) (y : E) (hy : g • p y = p y) :
    g • y = y := by
  obtain ⟨b, hb⟩ := hb
  have hc (c : ℝ) : IsCompact {z | f z ≤ c} := by
    have he : {z | f z ≤ c} = f ⁻¹' Icc b c := by
      ext z
      exact ⟨fun hz ↦ ⟨hb (mem_range_self z), hz⟩, fun hz ↦ hz.2⟩
    rw [he]
    exact hf.isCompact_preimage isCompact_Icc
  exact smul_eq_self_of_connectedComponentIn_fixedPoints hp g y
    (hw.exists_fixedPoint_mem_connectedComponentIn_of_circle f hhol hgen hc g (p y) hy)
