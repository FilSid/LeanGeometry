module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleQuotientChart
import Mathlib.Util.AssertNoSorry

open Filter Set MulAction KAWA LeanGeometry LeanGeometry.Kahler
open scoped Manifold ContDiff Topology

namespace LeanGeometry.Kahler.IsPositiveForm

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (t : ℝ) (x : hw.circleLevel u hgen t)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "I" => 𝓘(ℂ, Fin n → ℂ)
local notation "J" => 𝓘(ℂ, ℂ × E)
local notation "H" => (stabilizer Circle x.val)
local notation "L" => (hw.circleLevel u hgen t)
local notation "Q" => (orbitRel.Quotient Circle L)

example (C : hw.CircleQuotientChart u hgen t x) :
    ∀ᶠ p in 𝓝 (0 : ℂ × E), C.F p ∈ C.q.val.source ∧
      HasDerivAt (fun s : ℂ ↦ C.q.val (C.F (s, p.2)))
        (Complex.I • hw.chartGradient u C.q (C.q.val (C.F p))) p.1 :=
  C.generator

example (C : hw.CircleQuotientChart u hgen t x) {z : E} (hz : z ∈ C.U) :
    (C.σ z).val ∈ C.box.target ∧ C.box.symm (C.σ z).val = (C.y (t, z) • Complex.I, z) :=
  C.symm_σ hz

example [T2Space X] [Finite H]
    (hcyc : IsCyclic H) (ρ : ContRepresentation ℂ H E) (hi : Function.Injective ρ)
    (q : Chart n X) (hx : x.val ∈ q.val.source)
    (hne : Complex.I • hw.chartGradient u q (q.val x.val) ≠ 0)
    (F : ℂ × E → X) (h0 : F 0 = x.val) (hF : IsLocalDiffeomorphAt J I ω F 0)
    (hd : ∀ᶠ p in 𝓝 (0 : ℂ × E), F p ∈ q.val.source ∧
      HasDerivAt (fun s : ℂ ↦ q.val (F (s, p.2)))
        (Complex.I • hw.chartGradient u q (q.val (F p))) p.1)
    (hact : ∀ᶠ v in 𝓝 (0 : ℂ × E), F v = Circle.exp v.1.re • F (v.1.im • Complex.I, v.2))
    (he : ∀ h : H, ∀ᶠ p in 𝓝 (0 : ℂ × E), F (p.1, ρ h p.2) = h.val • F p)
    (htr : ∀ (r : ℝ) (p : ℂ × E), F ((r : ℂ) + p.1, p.2) = Circle.exp r • F p)
    {W : Set E} (hW : W ∈ 𝓝 0) :
    ∃ C : hw.CircleQuotientChart u hgen t x, C.ρ = ρ ∧ C.F = F ∧ (C.U : Set E) ⊆ W :=
  hw.exists_circleQuotientChart_of_flow_box u hgen t x hcyc ρ hi q hx hne F h0 hF hd hact he htr hW

variable [T2Space X] [PreconnectedSpace X] [FaithfulSMul Circle X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω fun y : X ↦ g • y)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) u t)

include hh hreg

example {W : Set E} (hW : W ∈ 𝓝 0) :
    ∃ C : hw.CircleQuotientChart u hgen t x, (C.U : Set E) ⊆ W :=
  hw.exists_circleQuotientChart_subset u hgen hh t hreg x hW

example : Nonempty (hw.CircleQuotientChart u hgen t x) :=
  hw.nonempty_circleQuotientChart u hgen hh t hreg x

-- The local quotient maps are the actual maps to circle orbits. All points
-- in the transverse domain retain their stabilizers, including the center.
example (p : Q) :
    ∃ b : L, Quotient.mk (orbitRel Circle L) b = p ∧
      let K := stabilizer Circle b.val
      Finite K ∧ IsCyclic K ∧
      ∃ (ρ : ContRepresentation ℂ K E), Function.Injective ρ ∧
        letI := linearSliceAction ρ
        letI : SMul K E := (linearSliceAction ρ).toSMul
        ∃ (U : SubMulAction K E) (V : Set Q) (σ : E → L),
          IsOpen (U : Set E) ∧ (0 : E) ∈ U ∧ IsOpen V ∧ p ∈ V ∧ σ 0 = b ∧
          (∀ z ∈ U, stabilizer Circle (σ z) = (stabilizer K z).map K.subtype) ∧
          ∃ e : orbitRel.Quotient K U ≃ₜ V, ∀ z : U,
            (e (Quotient.mk (orbitRel K U) z) : Q) = Quotient.mk (orbitRel Circle L) (σ z.val) := by
  induction p using Quotient.inductionOn with
  | _ b =>
    obtain ⟨C⟩ := hw.nonempty_circleQuotientChart u hgen hh t hreg b
    exact ⟨b, rfl, C.finite, C.cyclic, C.ρ, C.injective, C.U, C.V, C.σ, C.isOpen_U, C.zero_mem_U,
      C.isOpen_V, C.mem_V, C.σ_zero, C.stabilizer_eq, C.e, C.e_apply⟩

assert_no_sorry CircleQuotientChart
assert_no_sorry CircleQuotientChart.generator
assert_no_sorry CircleQuotientChart.symm_σ
assert_no_sorry exists_circleQuotientChart_of_flow_box
assert_no_sorry exists_circleQuotientChart_subset
assert_no_sorry nonempty_circleQuotientChart

end LeanGeometry.Kahler.IsPositiveForm
