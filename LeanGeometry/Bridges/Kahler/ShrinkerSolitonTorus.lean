module

public import LeanGeometry.Bridges.Kahler.ShrinkerTorusMoment
public import LeanGeometry.Bridges.Kahler.ShrinkerCompactAbelianTorus
public import LeanGeometry.Bridges.Kahler.ShrinkerTorusConvex
public import LeanGeometry.Analysis.MomentDirection
import LeanGeometry.Bridges.Kahler.ShrinkerFiniteCover
import LeanGeometry.Bridges.Kahler.ShrinkerMoment

/-! # The moment map of the soliton torus

Sun–Zhang, §3 through Lemma 3.3. The torus is the isometric closure of
the original rotated gradient flow. Its moment map is normalized by (3.2)
at the given soliton scale. The component along the dense one-parameter
subgroup is the original potential shifted by a constant, so it controls
the joint map and all nearby components.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Set Filter Multiplicative
open scoped ContDiff Manifold Topology

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℝ, V)
local notation "FunR" => C^∞⟮J, X; ℝ⟯

section Action

variable {G : Type*} [TopologicalSpace G] [Group G] [MulAction G X]

/-- A holomorphic torus action preserving the soliton data, with its smooth
moment map normalized in every direction at the original scale. -/
structure IsTorusMoment (hs : IsKahlerRicciShrinker w f a) [ContinuousSMul G X]
    (e : G ≃ₜ* (Fin k → Circle)) (μ : X → (Fin k → ℝ) →L[ℝ] ℝ) : Prop where
  holomorphic : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x)
  potential_invariant : ∀ (g : G) (x : X), f (g • x) = f x
  pairing : ∀ (g : G) (q : Chart n X) z, z ∈ q.val.target →
    ∀ u v, pullbackPairing w (fun x : X ↦ g • x) q z u v = w.val q z ![u,v]
  smooth : ContMDiff J 𝓘(ℝ, (Fin k → ℝ) →L[ℝ] ℝ) ∞ μ
  component : ∀ ξ : Fin k → ℝ, ∃ u : FunR, (∀ x, μ x ξ = u x) ∧
    (∀ (q : Chart n X) z, z ∈ q.val.target →
      torusGenerator e q z ξ = Complex.I • hs.positive.chartGradient u q z) ∧
    ∀ x, hs.positive.momentOperator f a u x = 0

variable {hs : IsKahlerRicciShrinker w f a} {e : G ≃ₜ* (Fin k → Circle)}
    {μ : X → (Fin k → ℝ) →L[ℝ] ℝ} [ContinuousSMul G X]

theorem IsTorusMoment.exists_isConvexChart (h : hs.IsTorusMoment e μ)
    (p : X) (W : Set X) (hW : W ∈ 𝓝 p) :
    ∃ U ⊆ W, p ∈ U ∧ TauCeti.IsConvexChart μ U :=
  hs.positive.exists_isConvexChart_torus e h.holomorphic h.pairing μ h.smooth
    (fun ξ ↦ (h.component ξ).imp fun _ hu ↦ ⟨hu.1, hu.2.1⟩) p W hW

end Action

variable [ConnectedSpace X]

/-- The soliton torus, with its actual time parametrization, and a common
proper moment map. Its original component solves (3.1) after the unique shift.
The range is closed and convex. Lemma 3.3 holds with a uniform lower bound
and compact sublevels for all sufficiently close directions. -/
theorem exists_rotated_gradient_momentMap (hs : IsKahlerRicciShrinker w f a) :
    letI := hs.positive.toEMetricSpace
    ∃ (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t)) (m : ℕ)
        (e : isometricFlowClosure Φ hi ≃ₜ* (Fin m → Circle)) (ξ : Fin m → ℝ)
        (μ : X → (Fin m → ℝ) →L[ℝ] ℝ) (c : ℝ),
      (∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      DenseRange (torusOneParameter ξ) ∧
      (∀ t, e.symm (torusOneParameter ξ t) = isometricFlowClosure.time Φ hi t) ∧
      hs.IsTorusMoment e μ ∧
      (∀ x, μ x ξ = f x - c) ∧
      (∀ x, hs.positive.momentOperator f a (f - ContMDiffMap.const c) x = 0) ∧
      (∀ t : ℝ, IsCompact {x | μ x ξ ≤ t}) ∧
      IsProperMap μ ∧ IsClosed (range μ) ∧ Convex ℝ (range μ) ∧
      ∃ b : ℝ, ∀ᶠ η in 𝓝 ξ, (∀ x, (μ x ξ + b) / 2 ≤ μ x η) ∧
        (∀ x, b ≤ μ x η) ∧ (∀ t : ℝ, IsCompact {x | μ x η ≤ t}) ∧
        IsProperMap (fun x ↦ μ x η) := by
  let := hs.positive.toEMetricSpace
  obtain ⟨Φ, hi, hsm, hγ, -, ha, m, e, ρ, hd, ht, hact⟩ := hs.exists_rotated_gradient_torus
  obtain ⟨ξ, rfl, -⟩ := existsUnique_torusOneParameter ρ
  have hh := fun g ↦ (ha g).1
  have hf := fun g ↦ (ha g).2
  have hΦ (t : ℝ) : ContMDiff M M ω (Φ t) := hh (isometricFlowClosure.time Φ hi (ofAdd t))
  have hp := fun g q z hz ↦ hs.positive.pullbackPairing_eq_of_rotated_gradient_flow_closure
    f Φ hi hγ hsm hΦ g q (z := z) hz
  obtain ⟨μ, hμ, hcomp⟩ := hs.exists_torus_momentMap e hh hf hp
  have h : hs.IsTorusMoment e μ := ⟨hh, hf, hp, hμ, hcomp⟩
  obtain ⟨c, hc⟩ := hs.existsUnique_moment_normalization.exists
  let F : FunR := f - ContMDiffMap.const c
  have hF (x : X) : hs.positive.momentOperator f a F x = 0 := by
    rw [← hs.positive.momentOperator_sub_const_left f c]
    exact hc.2 x
  obtain ⟨u, hu, hvel, hnorm⟩ := hcomp ξ
  have he : u = F := by
    refine (hs.existsUnique_torus_moment e hh hf hp ξ).unique ⟨hvel, hnorm⟩ ⟨?_, hF⟩
    intro q z hz
    rw [show F = f - ContMDiffMap.const c from rfl, hs.positive.chartGradient_sub_const f c q hz]
    let x := q.val.symm z
    have hx : x ∈ q.val.source := q.val.map_target hz
    have htime (t : ℝ) : torusFlow X e ξ t x = Φ t x := hact (ofAdd t) x
    have hv := (torusGenerator_spec e hh ξ).2.2 x 0 q
      (by rw [Flow.map_zero_apply]; exact hx)
    have hv' := (hγ x 0 trivial).2 q (by simpa only [Flow.map_zero_apply] using hx)
    simp only [htime, Flow.map_zero_apply, x, q.val.right_inv hz] at hv hv'
    exact hv.unique hv'
  rw [he] at hu
  have hK (t : ℝ) : IsCompact {x | μ x ξ ≤ t} := by
    simp_rw [hu]
    exact hc.1.isCompact_sublevel_potential t
  have hpr := isProperMap_of_isCompact_sublevel_apply hμ.continuous hK
  refine ⟨Φ, hi, m, e, ξ, μ, c, hγ, hd, ht, h, hu, hF, hK, hpr, hpr.isClosedMap.isClosed_range,
    hpr.convex_range_of_isConvexChart ?_,
    exists_eventually_isProperMap_apply_of_isConvexChart hμ.continuous hK h.exists_isConvexChart⟩
  intro x
  obtain ⟨U, -, hU⟩ := h.exists_isConvexChart x _ univ_mem
  exact ⟨U, hU⟩

end LeanGeometry.Kahler.IsKahlerRicciShrinker
