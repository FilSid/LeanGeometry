module

import LeanGeometry.Bridges.Kahler.ShrinkerMomentDirection
import LeanGeometry.Bridges.Kahler.ShrinkerTorusRegularValue
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler KAWA TauCeti Set Filter Topology
open scoped Manifold ContDiff

attribute [local instance] KAWA.real_smooth_manifold

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {G : Type*} [TopologicalSpace G] [Group G] [MulAction G X]
local notation "V" => (Fin n → ℂ)
local notation "J" => 𝓘(ℝ, V)

variable (hw : IsPositiveForm w) (e : G ≃ₜ* (Fin k → Circle))
    (hh : ∀ g : G, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun x : X ↦ g • x))
    (hp : ∀ (g : G) (q : Chart n X) z, z ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun x : X ↦ g • x) q z u v = w.val q z ![u, v])
    (μ : X → (Fin k → ℝ) →L[ℝ] ℝ)
    (hm : ∀ ξ : Fin k → ℝ, ∃ u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯, (∀ x, μ x ξ = u x) ∧
      ∀ (q : Chart n X) z, z ∈ q.val.target →
        torusGenerator e q z ξ = Complex.I • hw.chartGradient u q z)
    (ξ : Fin k → ℝ)

include hm

example (p : X) :
    p ∈ criticalPoints J (fun x ↦ μ x ξ) ↔
      torusGenerator e (achart V p) (chartAt V p p) ξ = 0 :=
  hw.mem_criticalPoints_torusComponent_iff e μ hm ξ p

variable [T2Space X] [IsTopologicalGroup G] [ContinuousSMul G X]

include hh hp

example (p : X)
    (hcrit : p ∈ criticalPoints J (fun x ↦ μ x ξ)) :
    ∀ᶠ q in 𝓝[criticalPoints J (fun x ↦ μ x ξ)] p, μ q ξ = μ p ξ :=
  hw.eventuallyEq_on_criticalPoints_torusComponent e hh hp μ hm ξ p hcrit

example
    (hproper : IsProperMap (fun x ↦ μ x ξ)) (a b : ℝ) :
    ((fun x ↦ μ x ξ) '' criticalPoints J (fun x ↦ μ x ξ) ∩ Icc a b).Finite :=
  hw.finite_criticalValues_torusComponent_inter_Icc e hh hp μ hm ξ hproper a b

example
    (hproper : IsProperMap (fun x ↦ μ x ξ)) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, IsRegularValue J 𝓘(ℝ) (fun x ↦ μ x ξ) t :=
  hw.exists_pos_forall_isRegularValue_torusComponent e hh hp μ hm ξ hproper

-- The same primitive integral direction gives an effective circle and an
-- interval of nonempty, compact, connected regular levels.
example [ConnectedSpace X] [NoncompactSpace X] (hμ : Continuous μ)
    (hK : ∀ t : ℝ, IsCompact {x | μ x ξ ≤ t})
    (hloc : ∀ x, ∀ W ∈ 𝓝 x, ∃ U ⊆ W, x ∈ U ∧ TauCeti.IsConvexChart μ U)
    {x₀ : X} (hneg : μ x₀ ξ < 0) {W : Set (Fin k → ℝ)} (hW : W ∈ 𝓝 ξ) :
    ∃ (c : ℝ) (v : Fin k → ℤ), 0 < c ∧ Finset.univ.gcd v = 1 ∧
      (c • fun i ↦ (v i : ℝ)) ∈ W ∧ Function.Injective (circleDirection v) ∧
      let u := fun x ↦ μ x (fun i ↦ (v i : ℝ))
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ, IsRegularValue J 𝓘(ℝ) u t ∧
        IsCompact {x | u x = t} ∧ IsConnected {x | u x = t} := by
  obtain ⟨c, v, hc, hg, hv, hi, -, -, hpr, hr, hl⟩ :=
    exists_primitive_moment_direction hμ hK hloc hneg hW
  obtain ⟨δ, hδ, hreg⟩ := hw.exists_pos_forall_isRegularValue_torusComponent e hh hp μ hm
    (fun i ↦ (v i : ℝ)) hpr
  refine ⟨c, v, hc, hg, hv, hi, δ, hδ, fun t ht ↦ ?_⟩
  obtain ⟨x, hx⟩ := hr t ht.1
  exact ⟨hreg t ht, hpr.isCompact_preimage (isCompact_singleton (x := t)), ⟨⟨x, hx⟩, hl t⟩⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.mem_criticalPoints_torusComponent_iff
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.eventuallyEq_on_criticalPoints_torusComponent
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.finite_criticalValues_torusComponent_inter_Icc
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_pos_forall_isRegularValue_torusComponent
