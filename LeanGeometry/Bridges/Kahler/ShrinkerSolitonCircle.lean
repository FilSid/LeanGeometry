module

public import LeanGeometry.Bridges.Kahler.ShrinkerSolitonTorus
public import LeanGeometry.Bridges.Kahler.ShrinkerTorusCircleReduction
public import LeanGeometry.Bridges.Kahler.ShrinkerTorusRegularValue
import LeanGeometry.Bridges.Kahler.ShrinkerMomentDirection
import LeanGeometry.Bridges.Kahler.ShrinkerMomentMinimum
import LeanGeometry.Bridges.Kahler.ShrinkerMoment
import LeanGeometry.Bridges.Kahler.ShrinkerCircleStabilizer
import Mathlib.Topology.Algebra.Module.TransferInstance

/-! # Effective Hamiltonian circles on noncompact Kähler–Ricci shrinkers

Choose one primitive integral direction and one interval of regular values
for the reductions on Sun–Zhang pp. 6 and 12. The choice is made on the
original manifold. The orbit covering criterion requires simple connectivity
of just one of the quotients in this interval.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Set MulAction Filter
open scoped ContDiff Manifold Topology

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X] [NoncompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℝ, V)
local notation "FunR" => C^∞⟮J, X; ℝ⟯

/-- The chosen ray meets any prescribed neighborhood of the original
direction. The Hamiltonian uses the primitive generator, with period 2π.
Regularity holds on the whole punctured interval, allowing zero to be critical. -/
theorem IsTorusMoment.exists_primitive_regular_component
    {G : Type*} [TopologicalSpace G] [Group G] [MulAction G X] [ContinuousSMul G X]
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
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ, TauCeti.IsRegularValue J 𝓘(ℝ) u t := by
  obtain ⟨r, v, hr, hv, hw, -, hu, hc, hp, hrange, hl⟩ :=
    exists_primitive_moment_direction h.smooth.continuous hK h.exists_isConvexChart hneg hW
  let η := fun i ↦ (v i : ℝ)
  obtain ⟨u, he, hg, hn⟩ := h.component η
  let _ := e.isTopologicalGroup
  have hreg := hs.positive.exists_pos_forall_isRegularValue_torusComponent
    e h.holomorphic h.pairing μ (fun ζ ↦ (h.component ζ).imp fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
    η hp
  have heq : (fun x ↦ μ x η) = u := funext he
  change μ x₀ η < 0 at hu
  rw [he] at hu
  change ∀ t, IsCompact {x | μ x η ≤ t} at hc
  change ∀ t, IsPreconnected {x | μ x η = t} at hl
  simp_rw [he] at hc hl
  change ∀ t, 0 < t → t ∈ range (fun x ↦ μ x η) at hrange
  rw [heq] at hreg hrange
  exact ⟨r, v, u, hr, hv, hw, he, hg, hn, hu, hc, heq ▸ hp, hl, hrange, hreg⟩

/-- Every connected noncompact shrinker admits an effective holomorphic
Hamiltonian circle as in Sun–Zhang §3. All sufficiently small positive levels
are compact, connected and regular with finite cyclic stabilizers. If the
ordinary quotient of any such level is simply connected, so is the shrinker.
There is no Ricci sign, splitting or simple-connectivity premise. -/
theorem exists_regular_hamiltonian_circle (hs : IsKahlerRicciShrinker w f a) :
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
          SimplyConnectedSpace X) := by
  let := hs.positive.toEMetricSpace
  obtain ⟨Φ, hi, m, e, ξ, μ, c, -, -, -, h, hf, hn, hK, -⟩ := hs.exists_rotated_gradient_momentMap
  obtain ⟨x₀, hx, -⟩ := (hs.sub_const c).range_moment (fun x ↦ by
    rw [IsPositiveForm.momentOperator_sub_const_left]
    exact hn x)
  have hneg : μ x₀ ξ < 0 := (hf x₀).trans_lt hx
  obtain ⟨_, v, u, -, hv, -, he, hg, hnorm, hu, hc, hp, hl, hr, δ, hδ, hreg⟩ :=
    h.exists_primitive_regular_component hK hneg univ_mem
  let := torusCircleAction X e v
  let := continuousSMul_torusCircleAction (X := X) e v
  have gen := hs.positive.hasDerivAt_torusCircleAction e v h.holomorphic u hg
  refine ⟨torusCircleAction X e v, continuousSMul_torusCircleAction e v, u, gen,
    faithfulSMul_torusCircleAction e v hv, contMDiff_torusCircleAction e v h.holomorphic,
    fun z ↦ h.potential_invariant (e.symm (circleDirection v z)),
    fun z ↦ h.pairing (e.symm (circleDirection v z)), hnorm, ⟨x₀, hu⟩,
    hc, hp, hl, hr, δ, hδ, ?_⟩
  intro t ht
  have htK : IsCompact {x | u x = t} := hp.isCompact_preimage (isCompact_singleton (x := t))
  refine ⟨hreg t ht, htK, ⟨hr t ht.1, hl t⟩,
    hs.positive.exists_bound_stabilizer_circleLevel u gen t (hreg t ht) htK, ?_⟩
  exact hs.simplyConnectedSpace_of_torusCircle_reduction e v h.holomorphic u hg hc μ he
    h.smooth.continuous h.exists_isConvexChart t (hreg t ht)

end LeanGeometry.Kahler.IsKahlerRicciShrinker
