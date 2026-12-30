module

import LeanGeometry.Bridges.Kahler.ShrinkerTorusCircleReduction
import LeanGeometry.Topology.OrbitCoveringProper
import LeanGeometry.Topology.OrbitCovering
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler KAWA Set MulAction
open scoped ContDiff Manifold Topology

section ClosedCover

variable {G E X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace E]
    [MulAction G X] {p : E → X}

example [PreconnectedSpace G] [MulAction G E] [ContinuousSMul G E]
    (hp : IsCoveringMap p) (hc : IsClosedMap p) (heq : ∀ (g : G) y, p (g • y) = g • p y)
    (g : G) (y : E)
    (h : ∃ x ∈ connectedComponentIn {z : X | g • z = z} (p y), ∀ a : G, a • x = x) :
    g • y = y :=
  smul_eq_self_of_isClosedMap_cover hp hc heq g y h

example [PathConnectedSpace G] [LocallyPathConnectedSpace G] [ContinuousSMul G X]
    [PreconnectedSpace X] [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) (hc : IsClosedMap p)
    (hcomp : ∀ (g : G) (x : X), g • x = x →
      ∃ z ∈ connectedComponentIn {w : X | g • w = w} x, ∀ a : G, a • z = z) :
    ∃ _ : MulAction G E, ContinuousSMul G E ∧
      (∀ (g : G) y, p (g • y) = g • p y) ∧ ∀ (g : G) y, g • p y = p y → g • y = y :=
  exists_continuousSMul_lift_of_isClosedMap_cover hp hc hcomp

end ClosedCover

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {G : Type*} [Group G] [TopologicalSpace G] [MulAction G X] [ContinuousSMul G X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    (e : G ≃ₜ* (Fin k → Circle)) (v : Fin k → ℤ)
    (hh : ∀ g : G,
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun x : X ↦ g • x))
    (hs : IsKahlerRicciShrinker w f a) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hu : ∀ (q : Chart n X) z, z ∈ q.val.target →
      torusGenerator e q z (fun i ↦ (v i : ℝ)) = Complex.I • hs.positive.chartGradient u q z)
    (hc : ∀ s, IsCompact {x | u x ≤ s})

include hh in
example [FaithfulSMul G X] (hv : Finset.univ.gcd v = 1) :
    letI := torusCircleAction X e v
    FaithfulSMul Circle X ∧ ContinuousSMul Circle X ∧
      (∀ (z : Circle) (x : X), z • x = e.symm (fun i ↦ z ^ v i) • x) ∧
      (∀ (t : ℝ) (x : X), Circle.exp t • x = torusFlow X e (fun i ↦ (v i : ℝ)) t x) ∧
      ∀ z : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun x : X ↦ z • x) :=
  ⟨faithfulSMul_torusCircleAction e v hv, continuousSMul_torusCircleAction e v,
    torusCircleAction_smul e v, torusCircleAction_exp_smul e v, contMDiff_torusCircleAction e v hh⟩

include hh hu in
example :
    letI := torusCircleAction X e v
    ∀ (x : X) (q : Chart n X), x ∈ q.val.source →
      HasDerivAt (fun t ↦ q.val (Circle.exp t • x))
        (Complex.I • hs.positive.chartGradient u q (q.val x)) 0 :=
  hs.positive.hasDerivAt_torusCircleAction e v hh u hu

example (t : ℝ) (x : X) :
    letI := torusCircleAction X e v
    x ∈ hs.positive.torusCircleLevel e v hh u hu t ↔ u x = t :=
  hs.positive.mem_torusCircleLevel e v hh u hu

variable (μ : X → (Fin k → ℝ) →L[ℝ] ℝ)
    (hμ : ∀ x, μ x (fun i ↦ (v i : ℝ)) = u x) (hcont : Continuous μ)
    (hloc : ∀ x, ∀ W ∈ 𝓝 x, ∃ U ⊆ W, x ∈ U ∧ TauCeti.IsConvexChart μ U)

include hc hμ hcont hloc

-- The entire preimage of the level carries the lifted action. The projection
-- identifies no two points on an orbit, even on a nonregular connected cover.
include hh hu in
example [PreconnectedSpace X] {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y]
    {p : Y → X} (hp : IsCoveringMap p) (t : ℝ) :
    letI := torusCircleAction X e v
    ∃ _ : MulAction Circle Y, ContinuousSMul Circle Y ∧
      (∀ (z : Circle) y, p (z • y) = z • p y) ∧
      (∀ (z : Circle) y, z • y = y ↔ z • p y = p y) ∧
      (∀ y, InjOn p (orbit Circle y)) ∧
      IsPreconnected {y | u (p y) = t} ∧
      ∀ (z : Circle) y, u (p y) = t → u (p (z • y)) = t := by
  let := torusCircleAction X e v
  obtain ⟨act, hact, heq, hfix, hlevel⟩ := hs.exists_torusCircle_lift e v hh u hu hc hp
  let q : Y →[Circle] X := ⟨p, heq⟩
  exact ⟨act, hact, heq, hfix, (injOn_orbit_iff_stabilizer (p := q)).mpr
    (fun z y ↦ (hfix z y).mpr), hs.isPreconnected_torusCircle_level_cover v u hc μ hμ
      hcont hloc hp t, fun z y hy ↦ (hlevel z y).trans hy⟩

example [ConnectedSpace X] (t : ℝ)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) u t)
    (hquot : letI := torusCircleAction X e v
      SimplyConnectedSpace (orbitRel.Quotient Circle
        (hs.positive.torusCircleLevel e v hh u hu t))) :
    SimplyConnectedSpace X :=
  hs.simplyConnectedSpace_of_torusCircle_reduction e v hh u hu hc μ hμ hcont hloc t hreg hquot

assert_no_sorry smul_eq_self_of_isClosedMap_cover
assert_no_sorry exists_continuousSMul_lift_of_isClosedMap_cover
assert_no_sorry torusCircleAction
assert_no_sorry torusCircleAction_smul
assert_no_sorry faithfulSMul_torusCircleAction
assert_no_sorry continuousSMul_torusCircleAction
assert_no_sorry torusCircleAction_exp_smul
assert_no_sorry contMDiff_torusCircleAction
assert_no_sorry IsPositiveForm.hasDerivAt_torusCircleAction
assert_no_sorry IsPositiveForm.torusCircleLevel
assert_no_sorry IsPositiveForm.mem_torusCircleLevel
assert_no_sorry IsKahlerRicciShrinker.exists_torusCircle_lift
assert_no_sorry IsKahlerRicciShrinker.isPreconnected_torusCircle_level_cover
assert_no_sorry IsKahlerRicciShrinker.simplyConnectedSpace_of_torusCircle_reduction
