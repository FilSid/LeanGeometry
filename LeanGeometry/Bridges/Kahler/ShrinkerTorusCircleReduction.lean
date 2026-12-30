module

public import LeanGeometry.Bridges.Kahler.ShrinkerTorusCircle
public import LeanGeometry.Bridges.Kahler.ShrinkerFiniteCover
public import LeanGeometry.Analysis.MomentDirection
import LeanGeometry.Topology.OrbitCoveringProper
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Topology.IsLocalHomeomorph

/-! # Coverings and reduction for integral Hamiltonian directions

Lift the circle action with unchanged stabilizers to every connected cover.
Local convexity of the joint moment map makes all lifted levels preconnected.
For a regular value, simple connectivity of the orbit quotient then suffices.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set MulAction
open scoped ContDiff Manifold Topology

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {G : Type*} [Group G] [TopologicalSpace G] [MulAction G X] [ContinuousSMul G X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    (e : G ≃ₜ* (Fin k → Circle)) (v : Fin k → ℤ)
    (hh : ∀ g : G,
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun x : X ↦ g • x))
    (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
local notation "V" => (Fin n → ℂ)

/-- A level of the component in direction `v` with its induced circle action. -/
@[expose] noncomputable def IsPositiveForm.torusCircleLevel (hw : IsPositiveForm w)
    (hu : ∀ (q : Chart n X) z, z ∈ q.val.target →
      torusGenerator e q z (fun i ↦ (v i : ℝ)) = Complex.I • hw.chartGradient u q z) (t : ℝ) :
    letI := torusCircleAction X e v
    SubMulAction Circle X := by
  let := torusCircleAction X e v
  let := continuousSMul_torusCircleAction (X := X) e v
  exact hw.circleLevel u (hw.hasDerivAt_torusCircleAction e v hh u hu) t

@[simp] theorem IsPositiveForm.mem_torusCircleLevel (hw : IsPositiveForm w)
    (hu : ∀ (q : Chart n X) z, z ∈ q.val.target →
      torusGenerator e q z (fun i ↦ (v i : ℝ)) = Complex.I • hw.chartGradient u q z)
    {t : ℝ} {x : X} :
    letI := torusCircleAction X e v
    x ∈ hw.torusCircleLevel e v hh u hu t ↔ u x = t := Iff.rfl

namespace IsKahlerRicciShrinker

variable (hs : IsKahlerRicciShrinker w f a)
    (hu : ∀ (q : Chart n X) z, z ∈ q.val.target →
      torusGenerator e q z (fun i ↦ (v i : ℝ)) = Complex.I • hs.positive.chartGradient u q z)
    (hc : ∀ t, IsCompact {x | u x ≤ t})

include hh hu hc in
/-- The Hamiltonian circle lifts equivariantly to every connected covering.
A point upstairs has exactly the stabilizer of its image, and its Hamiltonian
value is invariant under this same lifted action. -/
theorem exists_torusCircle_lift [PreconnectedSpace X]
    {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y] {p : Y → X} (hp : IsCoveringMap p) :
    letI := torusCircleAction X e v
    ∃ _ : MulAction Circle Y, ContinuousSMul Circle Y ∧
      (∀ (z : Circle) y, p (z • y) = z • p y) ∧
      (∀ (z : Circle) y, z • y = y ↔ z • p y = p y) ∧
      ∀ (z : Circle) y, u (p (z • y)) = u (p y) := by
  let := torusCircleAction X e v
  let := continuousSMul_torusCircleAction (X := X) e v
  let : LocallyPathConnectedSpace Circle :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace V X
  let := hp.isLocalHomeomorph.locallyPathConnectedSpace
  let : PathConnectedSpace Y := .of_locallyPathConnectedSpace
  have hg := hs.positive.hasDerivAt_torusCircleAction e v hh u hu
  have hhol := contMDiff_torusCircleAction (X := X) e v hh
  obtain ⟨act, hact, heq, hfix⟩ := exists_continuousSMul_lift_of_isClosedMap_cover hp
    (hs.isProperMap_cover hp).isClosedMap
    (hs.positive.exists_fixedPoint_mem_connectedComponentIn_of_circle u hhol hg hc)
  refine ⟨act, hact, heq, fun z y ↦ ⟨fun h ↦ (heq z y).symm.trans (congrArg p h),
    hfix z y⟩, ?_⟩
  intro z y
  rw [heq, hs.positive.potential_circle_smul u hg]

variable (μ : X → (Fin k → ℝ) →L[ℝ] ℝ)
    (hμ : ∀ x, μ x (fun i ↦ (v i : ℝ)) = u x) (hcont : Continuous μ)
    (hloc : ∀ x, ∀ W ∈ 𝓝 x, ∃ U ⊆ W, x ∈ U ∧ TauCeti.IsConvexChart μ U)

include hs hc hμ hcont hloc in
/-- Preconnectedness of the entire inverse image of each Hamiltonian level
holds on every connected cover, including at critical values. -/
theorem isPreconnected_torusCircle_level_cover
    {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y] {p : Y → X} (hp : IsCoveringMap p)
    (t : ℝ) : IsPreconnected {y | u (p y) = t} := by
  let : T2Space Y := hp.t2Space
  have hK (s : ℝ) : IsCompact {x | μ x (fun i ↦ (v i : ℝ)) ≤ s} := by
    simp_rw [hμ]
    exact hc s
  simp_rw [← hμ]
  exact isPreconnected_level_apply_comp_of_isConvexChart hcont hK hloc
    hp.isLocalHomeomorph (hs.isProperMap_cover hp) (fun i ↦ (v i : ℝ)) t

include hc hμ hcont hloc in
/-- For a regular Hamiltonian level in an integral direction, simple connectivity
of the reduced space implies simple connectivity of the complete shrinker. -/
theorem simplyConnectedSpace_of_torusCircle_reduction [ConnectedSpace X]
    (t : ℝ) (hreg : TauCeti.IsRegularValue 𝓘(ℝ, V) 𝓘(ℝ, ℝ) u t)
    (hquot : letI := torusCircleAction X e v
      SimplyConnectedSpace (orbitRel.Quotient Circle
        (hs.positive.torusCircleLevel e v hh u hu t))) :
    SimplyConnectedSpace X := by
  let := torusCircleAction X e v
  let := continuousSMul_torusCircleAction (X := X) e v
  exact hs.positive.simplyConnectedSpace_of_regular_circle_reduction u
    (hs.positive.hasDerivAt_torusCircleAction e v hh u hu)
    (contMDiff_torusCircleAction e v hh) hc t hquot
    (fun _ _ _ _ _ p hp _ ↦
      hs.isPreconnected_torusCircle_level_cover v u hc μ hμ hcont hloc hp t) hreg

end IsKahlerRicciShrinker
end LeanGeometry.Kahler
