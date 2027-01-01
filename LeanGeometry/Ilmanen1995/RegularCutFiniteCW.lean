module

public import LeanGeometry.Ilmanen1995.MaterialComponents
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import all LeanGeometry.Ilmanen1995.TriangleFlagComplex
import all LeanGeometry.Ilmanen1995.TriangleFlagEuler
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import Mathlib.Tactic.Linarith

/-! # Finite CW type of components of regular material cuts

The barycentric coordinates of the weak realization of the abstract flags
identify it with the geometric complex of the native mesh. Each component
of the material cut then corresponds to a finite CW subcomplex, including
the cells along the boundary.
-/

namespace LeanGeometry.Ilmanen1995

open Set Topology TauCeti

universe u

/-- On spaces of finite CW type, the mod-two singular Euler characteristic
agrees with the coefficient-independent Euler characteristic. -/
public theorem materialEulerCharacteristic_eq_eulerChar (X : Type u)
    [TopologicalSpace X] [FiniteCWType X] :
    materialEulerCharacteristic X = eulerChar X := by
  rw [eulerChar_eq_finsum_finrank_singularHomology X (ULift.{u} (ZMod 2))]
  simp [materialEulerCharacteristic, GradedObject.eulerChar, ComplexShape.χ]

namespace TriangleFlagIncidence

variable {V E T : Type u} (C : TriangleFlagIncidence V E T)
local notation "L" => V ⊕ (E ⊕ T)

private noncomputable def flags : AbstractSimplicialComplex L where
  toPreAbstractSimplicialComplex := C.abstractFlags
  singleton_mem i := ⟨Finset.singleton_nonempty i, C.exists_singleton_subset i⟩

variable [Finite V] [Finite E] [Finite T]

/-- Forgetting finite support takes each abstract flag simplex onto the
convex hull of its label vectors in the geometric flag complex. -/
private theorem range_realization_flags :
    range (fun x : C.flags.Realization ↦ (x.val : L → ℝ)) = C.complex.space := by
  classical
  let : DecidableEq L := Classical.decEq _
  let f := Finsupp.lcoeFun (R := ℝ) (α := L) (M := ℝ)
  have hf : (fun v : L ↦ f (Finsupp.single v (1 : ℝ))) = labelPoint := by
    funext v w
    simp [f, Finsupp.single_apply, flagLabelPoint_apply]
  have him (s : Finset L) :
      f '' convexHull ℝ (s.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (L →₀ ℝ)) =
        convexHull ℝ (s.image labelPoint : Set (L → ℝ)) := by
    rw [f.image_convexHull, Finset.coe_image, Finset.coe_image, image_image, hf]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨s, hs, hx⟩ := AbstractSimplicialComplex.mem_realization_iff.mp x.property
    apply C.complex.convexHull_subset_space (s := s.image labelPoint)
    · exact ⟨s, hs, rfl⟩
    rw [← him]
    exact ⟨x.val, hx, rfl⟩
  · intro hy
    obtain ⟨t, ht, hyt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hy
    change ∃ s ∈ C.flags, s.image labelPoint = t at ht
    obtain ⟨s, hs, rfl⟩ := ht
    rw [← him] at hyt
    obtain ⟨x, hx, rfl⟩ := hyt
    exact ⟨⟨x, AbstractSimplicialComplex.mem_realization_iff.mpr ⟨s, hs, hx⟩⟩, rfl⟩

end TriangleFlagIncidence

namespace ProperImmersedSurfaceSlice

open RelCWComplex in
/-- The preimage of a component is closed and contains every open cell
it meets, so it is a subcomplex of the finite CW model. -/
private theorem finiteCWType_component_of_homeomorph
    {M X : Type u} [TopologicalSpace M] [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]
    {A : Set M} (e : X ≃ₜ A) (c : ConnectedComponents A) :
    FiniteCWType ↥(materialComponent c) := by
  let P : Set A := ConnectedComponents.mk ⁻¹' {c}
  let U := e ⁻¹' P
  have hP : IsClosed P := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [show P = connectedComponent x from connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  let I (n : ℕ) := {i : cell (univ : Set X) n | openCell n i ⊆ U}
  have hU : ⋃ (n : ℕ) (j : I n), openCell (C := (univ : Set X)) n j.val = U := by
    refine subset_antisymm (iUnion₂_subset fun _ j ↦ j.property) ?_
    intro x hx
    have ht : x ∈ ⋃ (n : ℕ) (j : cell (univ : Set X) n), openCell n j := by
      rw [CWComplex.iUnion_openCell_eq_complex]
      exact mem_univ _
    obtain ⟨n, j, hj⟩ := mem_iUnion₂.mp ht
    have hpre : IsPreconnected (openCell n j) :=
      (convex_ball _ _).isPreconnected.image _ ((RelCWComplex.continuousOn n j).mono
        Metric.ball_subset_closedBall)
    have hI : j ∈ I n := by
      intro y hy
      have hy' := hpre.subset_connectedComponent hj hy
      exact (ConnectedComponents.coe_eq_coe'.mpr
        (e.continuous.mapsTo_connectedComponent x hy')).trans hx
    exact mem_iUnion₂.mpr ⟨n, ⟨j, hI⟩, hj⟩
  let B : CWComplex.Subcomplex (univ : Set X) :=
    ⟨U, I, hP.preimage e.continuous, by rw [empty_union]; exact hU⟩
  let g : ↥(B : Set X) ≃ₜ ↥(materialComponent c) :=
    (e.sets (s := U) (t := P) rfl).trans (IsEmbedding.subtypeVal.homeomorphImage P)
  exact g.symm.finiteCWType

private theorem finiteCWType_component_of_flagHomeomorph
    {M V E T : Type u} [TopologicalSpace M] [Finite V] [Finite E] [Finite T]
    {A : Set M} (C : TriangleFlagIncidence V E T) (H : C.complex.space ≃ₜ A)
    (c : ConnectedComponents A) : FiniteCWType ↥(materialComponent c) := by
  let e := (C.flags.realizationHomeomorphRange (Set.toFinite _)).trans
    (Homeomorph.setCongr C.range_realization_flags)
  let : LinearOrder (V ⊕ (E ⊕ T)) := IsWellOrder.linearOrder WellOrderingRel
  let := C.flags.realizationCWComplex
  have := C.flags.finite_realizationCWComplex
  exact finiteCWType_component_of_homeomorph (e.trans H) c

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : ProperImmersedSurfaceSlice M E} {p : E} {a r : ℝ} {m : ℕ}

/-- Each component of a regular closed ball cut has finite CW type on the
material surface. Its model includes the boundary of the cut. -/
public theorem finiteCWType_materialComponent_of_regular_ball (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x - p‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - p‖ ^ 2) (S.charts j x) ≠ 0)
    (c : ConnectedComponents ↥(S.position ⁻¹' Metric.closedBall p r)) :
    FiniteCWType ↥(materialComponent c) := by
  have : Nonempty M := by
    obtain ⟨x, _⟩ := ConnectedComponents.surjective_coe c
    exact ⟨x.val⟩
  have h := exists_regularBall_conformingNativeSideMesh S p hr hReg
  unfold HasConformingRegularBallNativeSideMesh at h
  obtain ⟨D, F, γ, n, t, k, q, l, d, C, _, _, mesh, _⟩ := h
  let : Finite _ := mesh.finiteInteriorSide C
  let : Finite _ := mesh.finiteBoundarySide C
  obtain ⟨T, H, _⟩ := C.exists_flagHomeomorph_of_closedSides hr mesh
  exact finiteCWType_component_of_flagHomeomorph T H c

/-- A covering cut supplies finite CW type for every material component. -/
public theorem IsCoveringMaterialCut.finiteCWType_materialComponent
    [MeasurableSpace E] [BorelSpace E] (hk : S.IsCoveringMaterialCut p a r m)
    (c : ConnectedComponents ↥(S.position ⁻¹' Metric.closedBall p r)) :
    FiniteCWType ↥(materialComponent c) :=
  finiteCWType_materialComponent_of_regular_ball (by linarith [hk.1.1, hk.1.2]) hk.2.1 c

end ProperImmersedSurfaceSlice
end LeanGeometry.Ilmanen1995
