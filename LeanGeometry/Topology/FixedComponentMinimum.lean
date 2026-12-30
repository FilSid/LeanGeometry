module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.ConnectedComponents

/-! # Minimizing an exhaustion on a stabilizer fixed set

For the orbit lifting step of Sun–Zhang, Proposition 3.10, it suffices
to have short curves through fixed points. No convergence of an infinite
gradient trajectory or smooth structure on a fixed set is required.
-/

public section

namespace LeanGeometry

open Set

/-- Every component of the fixed set of an element meets the global fixed
locus if through each of its points there is a short curve inside the fixed
set along which the derivative of an exhaustion vanishes only at global
fixed points. -/
theorem exists_fixedPoint_mem_connectedComponentIn_of_hasDerivAt
    {G X : Type*} [TopologicalSpace X] [T2Space X] [SMul G X] [ContinuousConstSMul G X]
    (f : X → ℝ) (hf : Continuous f) (hc : ∀ c, IsCompact {z | f z ≤ c})
    (g : G) (x : X) (hx : g • x = x)
    (hcurve : ∀ y : X, g • y = y → ∃ (U : Set ℝ) (γ : ℝ → X) (d : ℝ),
      IsOpen U ∧ IsPreconnected U ∧ 0 ∈ U ∧ γ 0 = y ∧ ContinuousOn γ U ∧
      (∀ t ∈ U, g • γ t = γ t) ∧ HasDerivAt (f ∘ γ) d 0 ∧
      (d = 0 → ∀ a : G, a • y = y)) :
    ∃ z ∈ connectedComponentIn {w : X | g • w = w} x, ∀ a : G, a • z = z := by
  let F := {w : X | g • w = w}
  have hF : IsClosed F := isClosed_eq (continuous_const_smul g) continuous_id
  have hK := (hc (f x)).inter_right (hF.connectedComponentIn (x := x))
  obtain ⟨y, ⟨hle, hy⟩, hmin⟩ := hK.exists_isMinOn
    ⟨x, show f x ≤ f x from le_rfl, mem_connectedComponentIn (show x ∈ F from hx)⟩ hf.continuousOn
  refine ⟨y, hy, ?_⟩
  obtain ⟨U, γ, d, hU, hI, h₀, he, hγ, hfix, hd, hcrit⟩ :=
    hcurve y (connectedComponentIn_subset F x hy)
  have hsub : γ '' U ⊆ connectedComponentIn F x := by
    rw [connectedComponentIn_eq hy]
    refine (hI.image γ hγ).subset_connectedComponentIn ⟨0, h₀, he⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hfix t ht
  have hm : IsLocalMin (f ∘ γ) 0 := by
    filter_upwards [hU.mem_nhds h₀] with t ht
    change f (γ 0) ≤ f (γ t)
    rw [he]
    by_cases ht' : f (γ t) ≤ f x
    · exact hmin ⟨ht', hsub ⟨t, ht, rfl⟩⟩
    exact le_trans hle (le_of_not_ge ht')
  exact hcrit (hm.hasDerivAt_eq_zero hd)

end LeanGeometry
