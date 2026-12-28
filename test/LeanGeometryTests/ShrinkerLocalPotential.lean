module

import LeanGeometry.Geometry.Kahler.LocalPotentialBound
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Filter Set Topology
open scoped Manifold ContDiff

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {j : X → Y}
  {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example [T2Space Y] [LocallyCompactSpace Y]
    (hw : IsPositiveForm w) {φ : FunR} (hφ : ddC n X φ = w)
    (hj : IsEmbedding j) {o : Y}
    {ι : Type*} [Fintype ι] (h : Y → ι → ℂ) (hc : Continuous h)
    (hr : ∀ y, h y ≠ 0 ↔ y ∈ range j)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ 2 ((h ∘ j) ∘ e.val.symm) z)
    (hproj : o ∉ range j → ∃ (s : ℕ) (u : Y → Fin s → ℂ), Continuous u ∧ s + 1 < n ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ 2 ((u ∘ j) ∘ e.val.symm) z) ∧
      {y | y ∉ range j ∧ u y = u o}.Finite)
    {U : Set Y} (ho : U ∈ 𝓝 o) (ψ : X → ℝ) (hp : ContinuousOn ψ (j ⁻¹' U))
    {B : ℝ} (hb : ∀ x, j x ∈ U → |ψ x| ≤ B)
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target → j (e.val.symm z) ∈ U →
      ContDiffAt ℝ 2 (ψ ∘ e.val.symm) z ∧ localDDC (ψ ∘ e.val.symm) z = w.val e z) :
    ∃ D : ℝ, ∀ᶠ y in 𝓝 o, ∀ x, j x = y → |φ x| ≤ D := by
  exact hw.bounded_of_local_potential hφ hj h hc hr hh hproj ho ψ hp hb hd

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.bounded_of_local_potential
