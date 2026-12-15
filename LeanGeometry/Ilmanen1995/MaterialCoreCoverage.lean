module

public import LeanGeometry.Ilmanen1995.CoreMaterialWork
public import LeanGeometry.Ilmanen1995.RegularAnnularCuts
import all LeanGeometry.Ilmanen1995.RegularBallFluxIdentity
import all LeanGeometry.Ilmanen1995.RegularBallWorkBound
import all LeanGeometry.Ilmanen1995.AnnularBoundaryCost
import all LeanGeometry.Ilmanen1995.RegularBallBoundaryComponents
import all LeanGeometry.Ilmanen1995.SimultaneousMaterialFlux
import all LeanGeometry.Ilmanen1995.MaterialSphereFlux
import all LeanGeometry.Ilmanen1995.SeparatedBoundaryCost
import all LeanGeometry.Ilmanen1995.CoreMaterialWork
import Mathlib.Tactic.Linarith

/-! # Every component of the selected cut meets a smaller ball -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold unitInterval

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "J°" => Ioo (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)
  [BorelSpace M]

local notation "J" => Ioo (1 : ℝ) 2
local notation "rad" => fun x : M ↦ ‖S.position x-y‖
local notation "shell" => (rad) ⁻¹' J
local notation "outer" => S.position ⁻¹' Metric.closedBall y 2

variable [T2Space M]
local notation "work" => radialWork S y
local notation "density" => S.secondFundamentalSq
local notation "κ" => S.radialCurvatureMajorant y K.gradient
local notation "energy" => ∫ x in (outer), density x ∂S.area
variable {r : ℝ}
local notation "cut" => S.position ⁻¹' Metric.closedBall y r
local notation "sph" => S.position ⁻¹' Metric.sphere y r
local notation "partEnergy" => ∫ x in (cut), density x ∂S.area

local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
variable [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E]

variable {s L : ℝ} {m : ℕ} {A U : Set M}

/-- Inclusion of material subsets reaches every connected component. -/
@[expose] public def CoversMaterialComponents {X : Type*} [TopologicalSpace X]
    (D A : Set X) : Prop :=
  ∃ h : D ⊆ A, Surjective (continuous_inclusion h).connectedComponentsMap

set_option maxHeartbeats 650000 in
private theorem core_meets_components (hr : r ∈ J) (hs : s ∈ Ioc (0:ℝ) 1)
    (hL : 16*((m:ℝ)+1) ≤ L) (he : L^3*(energy) < Real.pi/16)
    (ha : Real.pi*((m:ℝ)-1/8)*s^2 ≤ S.area.real (S.position ⁻¹' Metric.ball y s))
    (hFull : S.position ⁻¹' Metric.sphere y r ⊆ ⋃ j, (K.chart j).source)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x-y‖^2 = r^2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z)-y‖^2) (S.charts j x) ≠ 0)
    (hInt : Integrable κ (K.exteriorSlice r))
    (hc : (∫ z, κ z ∂K.exteriorSlice r) < 2*Real.pi*((m:ℝ)+1/2))
    (ht : HasMaterialCutTopology (cut) (sph) m)
    (hF : ∀ A Z : Set M, IsCompact A → IsCompact Z → Disjoint A Z →
      (cut) = A ∪ Z → ∃ U, IsOpen U ∧ A ⊆ U ∧ Disjoint U Z ∧
        (∫ x in A, radialWork S y x ∂S.area) = sphereFluxOn K U r) :
    CoversMaterialComponents (S.position ⁻¹' Metric.ball y s) (cut) := by
  let D := S.position ⁻¹' Metric.ball y s
  have hD : D ⊆ (cut) := preimage_mono
    ((Metric.ball_subset_ball (hs.2.trans hr.1.le)).trans Metric.ball_subset_closedBall)
  refine ⟨hD,?_⟩
  intro c
  obtain ⟨_,hFin,_,_,_,_,i,hi⟩ := ht
  obtain ⟨b,hb⟩ := hi.2 c
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe b
  let x' : ↥(cut) := inclusion i x
  have hx : ConnectedComponents.mk x' = c := hb
  by_contra hMiss
  let Z := (Subtype.val : ↥(cut) → M) '' connectedComponent x'
  let A := (Subtype.val : ↥(cut) → M) '' (connectedComponent x')ᶜ
  let := isCompact_iff_compactSpace.mp (S.proper.isCompact_preimage (isCompact_closedBall y r))
  have hz : IsCompact Z := isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hA : IsCompact A :=
    (isOpen_finite_component x').isClosed_compl.isCompact.image continuous_subtype_val
  have hd : Disjoint A Z := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,h⟩
    exact hu ((Subtype.ext h : v = u) ▸ hv)
  have heq : (cut) = A ∪ Z := by
    simp only [A,Z,← image_union,compl_union_self,image_univ,Subtype.range_coe]
  have hDA : D ⊆ A := by
    intro z hz'
    let u : ↥D := ⟨z,hz'⟩
    refine ⟨inclusion hD u,?_,rfl⟩
    intro hu
    exact hMiss ⟨ConnectedComponents.mk u,(ConnectedComponents.coe_eq_coe'.mpr hu).trans hx⟩
  obtain ⟨U,ho,hu,hZ,hflux⟩ := hF A Z hA hz hd heq
  have hau : A = U ∩ (cut) := by
    rw [heq,inter_union_distrib_left,inter_eq_self_of_subset_right hu,hZ.inter_eq,union_empty]
  have hl := large_part_work hr hs hL he ha ho hA hau (hDA.trans hu)
  rw [hflux] at hl
  refine separated_cost_impossible K ho hr.1 hFull hReg hInt hc hl x ?_
  intro z hz'
  have hmk : ConnectedComponents.mk (inclusion i z) = ConnectedComponents.mk x' :=
    congrArg (continuous_inclusion i).connectedComponentsMap hz'
  exact fun h ↦ disjoint_left.mp hZ h
    ⟨inclusion i z,ConnectedComponents.coe_eq_coe'.mp hmk,rfl⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
