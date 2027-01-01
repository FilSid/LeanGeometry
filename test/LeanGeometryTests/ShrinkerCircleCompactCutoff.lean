module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleCompactCutoff
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter KAWA MulAction Set
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] [T2Space X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ}

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))
local notation "M" => 𝓘(ℂ, Fin (m + 2) → ℂ)

example [FaithfulSMul Circle X] [PreconnectedSpace X]
    (hh : ∀ g : Circle, ContMDiff M M ω (fun y : X ↦ g • y))
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin (m + 2) → ℂ) 𝓘(ℝ, ℝ) u t)
    {W K : Set Q} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ φ : Q → ℝ, (∀ q ∈ K, φ q = 1) ∧ (∀ q ∉ W, φ q = 0) ∧
      ∀ (y : hw.circleLevel u hgen t) (B : hw.CircleQuotientChart u hgen t y) z,
        z ∈ B.U → DifferentiableAt ℝ (φ ∘ B.proj) z := by
  let A (y : hw.circleLevel u hgen t) :=
    (hw.nonempty_circleQuotientChart u hgen hh t hreg y).some
  have hv (q : Q) : ∃ i, q ∈ (A i).V := by
    obtain ⟨i, rfl⟩ := Quotient.exists_rep q
    exact ⟨i, (A i).mem_V⟩
  obtain ⟨φ, L, -, hl, hz, -, ho, hd⟩ :=
    exists_contDiff_cutoff_proj_of_isCompact A hh hv hW hK hKW
  refine ⟨φ, ho, fun q hq ↦ hz q fun h ↦ hq (hl h), fun y B z hz ↦ ?_⟩
  exact ((hd y B).contDiffAt (B.isOpen_U.mem_nhds hz)).differentiableAt (by simp)

assert_no_sorry exists_contDiff_cutoff_proj_of_isCompact

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
