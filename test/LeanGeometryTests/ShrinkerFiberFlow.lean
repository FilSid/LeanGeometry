module

import LeanGeometry.Geometry.Kahler.FiberFlow
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Set Topology Function
open scoped ContDiff

variable {n d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}

example (Φ : Flow ℝ X) (hπ : IsQuotientMap π)
    (hf : ∀ t x y, π x = π y → π (Φ t x) = π (Φ t y)) :
    ∃! Ψ : Flow ℝ Y, ∀ t x, π (Φ t x) = Ψ t (π x) :=
  existsUnique_quotient_flow Φ hπ hf

assert_no_sorry LeanGeometry.Kahler.existsUnique_quotient_flow

variable [ChartedSpace (Fin n → ℂ) X]

example (Φ : Flow ℝ X)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hπ : IsQuotientMap π) (p : Y → Fin d → ℂ) (hp : Injective p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ ((p ∘ π) ∘ e.val.symm) z)
    {I : Type*} (m : I → ℕ) (F : I → Type*) [∀ i, TopologicalSpace (F i)]
    [∀ i, ChartedSpace (Fin (m i) → ℂ) (F i)] [∀ i, CompactSpace (F i)]
    [∀ i, PreconnectedSpace (F i)] (u : ∀ i, F i → X) (hu : ∀ i, Continuous (u i))
    (hd : ∀ i (a : Chart (m i) (F i)) (e : Chart n X) z, z ∈ a.val.target →
      u i (a.val.symm z) ∈ e.val.source → DifferentiableAt ℂ (e.val ∘ u i ∘ a.val.symm) z)
    (hchain : ∀ x y, π x = π y →
      Relation.ReflTransGen (fun a b ↦ ∃ i, a ∈ range (u i) ∧ b ∈ range (u i)) x y) :
    ∃! Ψ : Flow ℝ Y, ∀ t x, π (Φ t x) = Ψ t (π x) :=
  existsUnique_descended_flow Φ hΦ hπ p hp hh m F u hu hd hchain

example {m : ℕ} (Φ : Flow ℝ X)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (hπ : IsQuotientMap π) (p : Y → Fin d → ℂ) (hp : IsEmbedding p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (F : Y → Type*) [∀ y, TopologicalSpace (F y)]
    [∀ y, ChartedSpace (Fin m → ℂ) (F y)] [∀ y, CompactSpace (F y)]
    [∀ y, PreconnectedSpace (F y)] (u : ∀ y, F y → X) (hu : ∀ y, Continuous (u y))
    (hd : ∀ y (a : Chart m (F y)) (e : Chart n X) z, z ∈ a.val.target →
      u y (a.val.symm z) ∈ e.val.source → ContDiffAt ℂ 2 (e.val ∘ u y ∘ a.val.symm) z)
    (hcover : ∀ y x, π x = y → ∃ v, u y v = x) :
    ∃! Ψ : Flow ℝ Y, ∀ t x, π (Φ t x) = Ψ t (π x) :=
  existsUnique_descended_flow_of_cover Φ
    (fun t e q z hz hq ↦ (hreg t e q z hz hq).1.differentiableAt two_ne_zero)
    hπ p hp.injective (fun e z hz ↦ (hh e z hz).differentiableAt (by simp))
    (fun _ ↦ m) F u hu (fun y a e z hz he ↦ (hd y a e z hz he).differentiableAt two_ne_zero)
    hcover

assert_no_sorry LeanGeometry.Kahler.existsUnique_descended_flow
assert_no_sorry LeanGeometry.Kahler.existsUnique_descended_flow_of_cover
