module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleTransition
import LeanGeometry.Bridges.Kahler.ShrinkerCircleQuotientChart
import Mathlib.Util.AssertNoSorry

/-! Transitions on the actual level and at two centers lying in the same orbit. -/

open LeanGeometry.Kahler KAWA Filter Set
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x y : hw.circleLevel u hgen t}
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω fun y : X ↦ g • y)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "K" => 𝓘(ℂ, E)

include hh in
example (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t y)
    {z v : E} {g : Circle} (hz : z ∈ C.U)
    (hv : v ∈ D.U) (hg : g • C.σ z = D.σ v) :
    ∃ (A : E → E) (B : E → ℂ), A z = v ∧
      B z = D.y (t,v) • Complex.I - C.y (t,z) • Complex.I ∧
      IsLocalDiffeomorphAt K K ω A z ∧ ContDiffAt ℂ ω B z ∧
      ∀ᶠ p in 𝓝 (C.y (t,z) • Complex.I,z), p ∈ C.box.source ∧
        (p.1 + B p.2,A p.2) ∈ D.box.source ∧
        g • C.F p = D.F (p.1 + B p.2,A p.2) ∧
        D.box.symm (g • C.F p) = (p.1 + B p.2,A p.2) :=
  C.exists_holomorphic_transition D hh hz hv hg

-- Start with regularity of the value, and use the two independent charts at x and y.
include hh in
example [FaithfulSMul Circle X] [T2Space X] [PreconnectedSpace X]
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) u t)
    {g : Circle} (hg : g • x = y) :
    ∃ (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t y)
      (A : E → E) (B : E → ℂ), A 0 = 0 ∧ B 0 = 0 ∧
      IsLocalDiffeomorphAt K K ω A 0 ∧ ContDiffAt ℂ ω B 0 ∧
      ∀ᶠ p : ℂ × E in 𝓝 0, p ∈ C.box.source ∧ (p.1 + B p.2,A p.2) ∈ D.box.source ∧
        g • C.F p = D.F (p.1 + B p.2,A p.2) ∧
        D.box.symm (g • C.F p) = (p.1 + B p.2,A p.2) := by
  obtain ⟨C⟩ := hw.nonempty_circleQuotientChart u hgen hh t hreg x
  obtain ⟨D⟩ := hw.nonempty_circleQuotientChart u hgen hh t hreg y
  have h : g • C.σ 0 = D.σ 0 := by rw [C.σ_zero, D.σ_zero, hg]
  refine ⟨C, D, ?_⟩
  simpa only [C.y_zero, D.y_zero, zero_smul, sub_self, Prod.mk_zero_zero] using
    C.exists_holomorphic_transition D hh C.zero_mem_U D.zero_mem_U h

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.exists_holomorphic_transition
