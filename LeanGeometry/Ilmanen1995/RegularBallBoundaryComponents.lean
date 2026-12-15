module

public import LeanGeometry.Ilmanen1995.RegularBallComponentEuler
public import LeanGeometry.Ilmanen1995.NativeSphereFenchelMajorant
public import LeanGeometry.Ilmanen1995.RegularBallSignedCurvature
public import LeanGeometry.Ilmanen1995.RegularBallExteriorCurvatureIdentity
import all LeanGeometry.Ilmanen1995.CompactOpenCurvatureEnergy
import all LeanGeometry.Ilmanen1995.RegularBallSignedCurvature
import Mathlib.Tactic.Linarith

/-! # Every low-energy component of a regular closed cut meets the sphere -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff ENNReal Manifold
open TopologicalSpace (Opens)

namespace ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "planeModel" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [ChartedSpace Plane M] [T2Space M] [SecondCountableTopology M]
  [IsManifold planeModel ∞ M] (S : ProperImmersedSurfaceSlice M E)
  [Nonempty M] (y : E) {r : ℝ}
local notation "cut" => S.position ⁻¹' Metric.closedBall y r
local notation "sph" => S.position ⁻¹' Metric.sphere y r

private theorem isOpen_finite_component {X : Type*} [TopologicalSpace X]
    [Finite (ConnectedComponents X)] (x : X) : IsOpen (connectedComponent x) := by
  let : T1Space (ConnectedComponents X) := by
    constructor
    intro a
    obtain ⟨u,rfl⟩ := ConnectedComponents.surjective_coe a
    rw [← ConnectedComponents.isQuotientMap_coe.isClosed_preimage]
    convert (isClosed_connectedComponent (x := u)) using 1
    ext z
    exact ConnectedComponents.coe_eq_coe'
  exact ConnectedComponents.discreteTopology_iff.mp (by infer_instance) x

omit [Nonempty M] in
private theorem sphere_surjects_components [Finite (ConnectedComponents ↥(cut))]
    (he : (∫ x in (cut), S.secondFundamentalSq x ∂S.area) < Real.pi/2) :
    Surjective (continuous_inclusion
      (show (sph) ⊆ (cut) from preimage_mono Metric.sphere_subset_closedBall)).connectedComponentsMap := by
  intro c
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  by_contra hn
  let Z := (Subtype.val : ↥(cut) → M) '' connectedComponent x
  have hZ : Z ⊆ S.position ⁻¹' Metric.ball y r := by
    rintro _ ⟨p,hp,rfl⟩
    rcases (Metric.mem_closedBall.mp p.property).eq_or_lt with heq | hlt
    · exact (hn ⟨ConnectedComponents.mk (⟨p.val, Metric.mem_sphere.mpr heq⟩ : ↥(sph)),
        ConnectedComponents.coe_eq_coe'.mpr hp⟩).elim
    exact hlt
  have hs : Z ⊆ (cut) := hZ.trans (preimage_mono Metric.ball_subset_closedBall)
  have hc : IsCompact (cut) := S.proper.isCompact_preimage (isCompact_closedBall y r)
  have hz : IsCompact Z := hc.of_isClosed_subset
    (hc.isClosed.isClosedMap_subtype_val _ isClosed_connectedComponent) hs
  obtain ⟨U,hU,hEq⟩ := isOpen_induced_iff.mp (isOpen_finite_component x)
  have ho : IsOpen Z := by
    have h : Z = U ∩ S.position ⁻¹' Metric.ball y r := by
      ext p
      constructor
      · intro hp
        refine ⟨?_,hZ hp⟩
        obtain ⟨z,hz',rfl⟩ := hp
        exact (show z ∈ Subtype.val ⁻¹' U from hEq.symm ▸ hz')
      intro hp
      let p' : ↥(cut) := ⟨p,Metric.ball_subset_closedBall hp.2⟩
      exact ⟨p',hEq ▸ (show p' ∈ Subtype.val ⁻¹' U from hp.1),rfl⟩
    rw [h]
    exact hU.inter (Metric.isOpen_ball.preimage S.proper.continuous)
  exact S.no_compact_open_of_small_energy hc he Z ⟨_,x,mem_connectedComponent,rfl⟩ hz ho hs

private theorem cut_component_bounds (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x-y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0)
    (he : (∫ x in (cut), S.secondFundamentalSq x ∂S.area) < Real.pi/2) :
    Finite (ConnectedComponents ↥(cut)) ∧ Finite (ConnectedComponents ↥(sph)) ∧
    materialEulerCharacteristic ↥(cut) ≤ (Nat.card (ConnectedComponents ↥(cut)) : ℤ) ∧
    Nat.card (ConnectedComponents ↥(cut)) ≤ Nat.card (ConnectedComponents ↥(sph)) := by
  let := S.area_compact_finite
  have hK : IsCompact (cut) := S.proper.isCompact_preimage (isCompact_closedBall y r)
  have he' := (setIntegral_mono_set (μ := S.area)
    (s := S.position ⁻¹' Metric.ball y r)
    (S.continuous_secondFundamentalSq.continuousOn.integrableOn_compact hK)
    (Eventually.of_forall S.secondFundamentalSq_nonneg)
    (Eventually.of_forall fun _ ↦ @Metric.ball_subset_closedBall E _ y r _)).trans_lt he
  obtain ⟨hc,hχ⟩ := S.euler_le_components_of_regular_ball_of_small_energy y hr hReg he'
  have hb : Finite (ConnectedComponents ↥(sph)) :=
    (S.exists_nativeSphereFenchel_traces y hr hReg).1
  exact ⟨hc,hb,hχ,Nat.card_le_card_of_surjective _ (S.sphere_surjects_components y he)⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
