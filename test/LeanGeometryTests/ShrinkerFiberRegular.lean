module

import LeanGeometry.Geometry.Kahler.FiberRegular
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Function Filter Set Topology

variable {n k d : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [TopologicalSpace Y] {π : X → Y}
local notation "V(" m ")" => (Fin m → ℂ)
variable {p : Y → V(d)} {y : Y}

example : y ∈ regularValues n k π p ↔
    y ∈ regularBase p k ∧ ∀ g : OpenPartialHomeomorph Y V(k), IsEmbeddedChartAt p g y →
    ∀ (e : Chart n X) z, z ∈ e.val.target → π (e.val.symm z) = y →
      Surjective (fderiv ℂ (g ∘ π ∘ e.val.symm) z) :=
  Iff.rfl

example {g : OpenPartialHomeomorph Y V(k)} {u : V(n) → Y} {z : V(n)}
    (hg : IsEmbeddedChartAt p g (u z)) (hu : ContinuousAt u z)
    (hd : DifferentiableAt ℂ (p ∘ u) z) : DifferentiableAt ℂ (g ∘ u) z :=
  hg.differentiableAt_comp hu hd

example {Φ : Flow ℝ X} {Ψ : Flow ℝ Y} (hπ : Continuous π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ ((p ∘ π) ∘ e.val.symm) z)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (he : ∀ t x, π (Φ t x) = Ψ t (π x))
    (hΨ : ∀ t y, HasHolomorphicGerm p (Ψ t) y) (k : ℕ) :
    IsInvariant Ψ (regularValues n k π p) :=
  regularValues_invariant hπ hh hΦ he hΨ k

example (Φ : Flow ℝ X)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hπ : IsQuotientMap π) (p : Y → Fin d → ℂ) (hp : IsEmbedding p) (hdesc : HasAnalyticDescent n π p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ ((p ∘ π) ∘ e.val.symm) z)
    {I : Type*} (m : I → ℕ) (F : I → Type*) [∀ i, TopologicalSpace (F i)]
    [∀ i, ChartedSpace (Fin (m i) → ℂ) (F i)] [∀ i, CompactSpace (F i)]
    [∀ i, PreconnectedSpace (F i)] (u : ∀ i, F i → X) (hu : ∀ i, Continuous (u i))
    (hd : ∀ i (a : Chart (m i) (F i)) (e : Chart n X) z, z ∈ a.val.target →
      u i (a.val.symm z) ∈ e.val.source → DifferentiableAt ℂ (e.val ∘ u i ∘ a.val.symm) z)
    (hchain : ∀ x y, π x = π y →
      Relation.ReflTransGen (fun a b ↦ ∃ i, a ∈ range (u i) ∧ b ∈ range (u i)) x y) :
    ∃! Ψ : Flow ℝ Y, (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      (∀ t y, HasHolomorphicGerm p (Ψ t) y) ∧ ∀ k, IsInvariant Ψ (regularValues n k π p) :=
  existsUnique_descended_analytic_flow Φ hΦ hπ p hp hdesc hh m F u hu hd hchain

assert_no_sorry LeanGeometry.Kahler.regularValues
assert_no_sorry LeanGeometry.Kahler.IsEmbeddedChartAt.differentiableAt_comp
assert_no_sorry LeanGeometry.Kahler.regularValues_invariant
assert_no_sorry LeanGeometry.Kahler.existsUnique_descended_analytic_flow
