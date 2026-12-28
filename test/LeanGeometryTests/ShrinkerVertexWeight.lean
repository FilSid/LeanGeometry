module

import LeanGeometry.Geometry.Kahler.VertexWeight
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Filter Real Set Topology
open scoped Manifold ContDiff

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {w : ↥(closedForms n X)} {m : ℕ} {j : X → Y} {Φ : Flow ℝ X} {Ψ : Flow ℝ Y} {o : Y}
    {E : Y → Type*} [∀ y, AddCommMonoid (E y)] [∀ y, Module ℂ (E y)]
    {I : Type*} [Fintype I] {r : I → ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example [T2Space Y] [LocallyCompactSpace Y]
    (hw : IsPositiveForm w) {f : FunR} (heq : hw.ricci + ddC n X f = w)
    (hj : IsEmbedding j)
    {ι : Type*} [Fintype ι] (h : Y → ι → ℂ) (hc : Continuous h)
    (hr : ∀ y, h y ≠ 0 ↔ y ∈ range j)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ 2 ((h ∘ j) ∘ e.val.symm) z)
    (hproj : o ∉ range j → ∃ (s : ℕ) (u : Y → Fin s → ℂ), Continuous u ∧ s + 1 < n ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ 2 ((u ∘ j) ∘ e.val.symm) z) ∧
      {y | y ∉ range j ∧ u y = u o}.Finite)
    {U : Set Y} (ho : U ∈ 𝓝 o) (ψ : X → ℝ) (hp : ContinuousOn ψ (j ⁻¹' U))
    {B : ℝ} (hb : ∀ x, j x ∈ U → |ψ x| ≤ B)
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target → j (e.val.symm z) ∈ U →
      ContDiffAt ℝ 2 (ψ ∘ e.val.symm) z ∧ localDDC (ψ ∘ e.val.symm) z = w.val e z)
    {d : ℕ} {q : Y → Fin d → ℂ} (hq : IsInducing q) (hzero : q o = 0)
    {β : Fin d → ℝ} (hβ : ∀ k, 0 < β k)
    (hscale : ∀ y t k, q (Ψ t y) k = (exp (β k * t) : ℂ) * q y k)
    (A : AnticanonicalFamily (n := n) m j Φ Ψ o E r) (hm : 0 < m) (i : I)
    (hi : A.σ i o ≠ 0) :
    ∃ D : ℝ, ∀ᶠ p in 𝓝 o, ∀ x, j x = p →
      let e := achart V x
      |f x - log (metricMatrix w e (e.val x)).det.re +
        log (Complex.normSq ((A.T e (j x) (A.σ i (j x)))⁻¹)) / (m : ℝ)| ≤ D := by
  exact hw.anticanonical_weight_bounded heq hj h hc hr hh hproj ho ψ hp hb hd
    hq hzero hβ hscale A hm i hi

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.anticanonical_weight_bounded
