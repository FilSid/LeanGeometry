module

import LeanGeometry.Bridges.Kahler.ShrinkerSolitonCircle
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler LeanGeometry.Kahler.IsKahlerRicciShrinker
open KAWA Set MulAction Filter
open scoped ContDiff Manifold Topology

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X] [NoncompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℝ, V)
local notation "FunR" => C^∞⟮J, X; ℝ⟯

example {G : Type*} [TopologicalSpace G] [Group G] [MulAction G X] [ContinuousSMul G X]
    {hs : IsKahlerRicciShrinker w f a} {e : G ≃ₜ* (Fin k → Circle)}
    {μ : X → (Fin k → ℝ) →L[ℝ] ℝ} (h : hs.IsTorusMoment e μ)
    {ξ : Fin k → ℝ} (hK : ∀ t : ℝ, IsCompact {x | μ x ξ ≤ t})
    {x₀ : X} (hneg : μ x₀ ξ < 0) {W : Set (Fin k → ℝ)} (hW : W ∈ 𝓝 ξ) :
    ∃ (r : ℝ) (v : Fin k → ℤ) (u : FunR), 0 < r ∧ Finset.univ.gcd v = 1 ∧
      (r • fun i ↦ (v i : ℝ)) ∈ W ∧
      (∀ x, μ x (fun i ↦ (v i : ℝ)) = u x) ∧
      (∀ (q : Chart n X) z, z ∈ q.val.target →
        torusGenerator e q z (fun i ↦ (v i : ℝ)) = Complex.I • hs.positive.chartGradient u q z) ∧
      (∀ x, hs.positive.momentOperator f a u x = 0) ∧
      u x₀ < 0 ∧ (∀ t, IsCompact {x | u x ≤ t}) ∧ IsProperMap u ∧
      (∀ t, IsPreconnected {x | u x = t}) ∧ (∀ t, 0 < t → t ∈ range u) ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ, TauCeti.IsRegularValue J 𝓘(ℝ) u t :=
  h.exists_primitive_regular_component hK hneg hW

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.IsTorusMoment.exists_primitive_regular_component

example (hs : IsKahlerRicciShrinker w f a) :
    ∃ (_ : MulAction Circle X) (_ : ContinuousSMul Circle X) (u : FunR)
        (hgen : ∀ (x : X) (q : Chart n X), x ∈ q.val.source →
          HasDerivAt (fun t ↦ q.val (Circle.exp t • x))
            (Complex.I • hs.positive.chartGradient u q (q.val x)) 0),
      FaithfulSMul Circle X ∧
      (∀ z : Circle, ContMDiff M M ω (fun x : X ↦ z • x)) ∧
      (∀ (z : Circle) (x : X), f (z • x) = f x) ∧
      (∀ (g : Circle) (q : Chart n X) z, z ∈ q.val.target →
        ∀ v₁ v₂, pullbackPairing w (fun x : X ↦ g • x) q z v₁ v₂ = w.val q z ![v₁,v₂]) ∧
      (∀ x, hs.positive.momentOperator f a u x = 0) ∧ (∃ x, u x < 0) ∧
      (∀ t, IsCompact {x | u x ≤ t}) ∧ IsProperMap u ∧
      (∀ t, IsPreconnected {x | u x = t}) ∧ (∀ t, 0 < t → t ∈ range u) ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ, TauCeti.IsRegularValue J 𝓘(ℝ) u t ∧
        IsCompact {x | u x = t} ∧ IsConnected {x | u x = t} ∧
        (∃ N : ℕ, ∀ x : hs.positive.circleLevel u hgen t, Finite (stabilizer Circle x) ∧
          IsCyclic (stabilizer Circle x) ∧ Nat.card (stabilizer Circle x) ≤ N) ∧
        (SimplyConnectedSpace (orbitRel.Quotient Circle (hs.positive.circleLevel u hgen t)) →
          SimplyConnectedSpace X) :=
  hs.exists_regular_hamiltonian_circle

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_regular_hamiltonian_circle

-- A single level can be taken below any prescribed positive bound.
-- The implication concerns the underlying topological quotient.
example (hs : IsKahlerRicciShrinker w f a) (ε : ℝ) (hε : 0 < ε) :
    ∃ (_ : MulAction Circle X) (_ : ContinuousSMul Circle X) (u : FunR)
        (hgen : ∀ (x : X) (q : Chart n X), x ∈ q.val.source →
          HasDerivAt (fun t ↦ q.val (Circle.exp t • x))
            (Complex.I • hs.positive.chartGradient u q (q.val x)) 0) (t : ℝ),
      FaithfulSMul Circle X ∧ (∀ x, hs.positive.momentOperator f a u x = 0) ∧
      t ∈ Ioo 0 ε ∧ TauCeti.IsRegularValue J 𝓘(ℝ) u t ∧
      IsCompact {x | u x = t} ∧ IsConnected {x | u x = t} ∧
      (∀ x : hs.positive.circleLevel u hgen t, Finite (stabilizer Circle x)) ∧
      (SimplyConnectedSpace (orbitRel.Quotient Circle (hs.positive.circleLevel u hgen t)) →
        SimplyConnectedSpace X) := by
  obtain ⟨A, C, u, hgen, hfaith, -, -, -, hn, -, -, -, -, -, δ, hδ, H⟩ :=
    hs.exists_regular_hamiltonian_circle
  obtain ⟨t, ht, h⟩ := exists_between (lt_min hε hδ)
  obtain ⟨hreg, hK, hconn, ⟨_, hstab⟩, hred⟩ := H t ⟨ht, (lt_min_iff.mp h).2⟩
  exact ⟨A, C, u, hgen, t, hfaith, hn, ⟨ht, (lt_min_iff.mp h).1⟩, hreg, hK, hconn,
    fun x ↦ (hstab x).1, hred⟩
