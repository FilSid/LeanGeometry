module

public import LeanGeometry.Ilmanen1995.MaterialComponents
import LeanGeometry.Ilmanen1995.PunctureRemovalSubsurfaceHomology
import all LeanGeometry.Ilmanen1995.MaterialComponents
import all LeanGeometry.Ilmanen1995.PunctureRemovalSubsurfacePush
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Piecewise

/-! # The topology of each component of a material cut

For the cuts in Ilmanen (1995), §4, Theorem 1(iii), every component meets
the boundary. No connected component of the interior can then be compact.
The interior has zero homology in degrees at least two, and an inward
collar push gives the same vanishing for the cut. The equality of the
Euler characteristic with the number of components forces the first
mod-two homology to vanish as well.

Each component is a retract of the full cut. Restricting the smooth
structure to that component gives a material cut of Euler characteristic
one, with boundary exactly its intersection with the original boundary.
-/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open AlgebraicTopology CategoryTheory Function Set Topology
open scoped ContDiff Manifold

universe u

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

private abbrev ModTwo := ULift.{u} (ZMod 2)

private noncomputable abbrev homology (n : ℕ) (Y : Type u) [TopologicalSpace Y] :
    ModuleCat.{u} ModTwo.{u} :=
  ((singularHomologyFunctor (ModuleCat.{u} ModTwo.{u}) n).obj
    (ModuleCat.of ModTwo.{u} ModTwo.{u})).obj (TopCat.of Y)

private theorem finrank_homology_zero_eq_card (Y : Type u) [TopologicalSpace Y]
    [LocallyPathConnectedSpace Y] [Finite (ConnectedComponents Y)] :
    Module.finrank ModTwo.{u} (homology 0 Y) = Nat.card (ConnectedComponents Y) := by
  classical
  let e := connectedComponentsEquivZerothHomotopy (X := Y)
  let _ := Fintype.ofFinite (ConnectedComponents Y)
  let _ := Fintype.ofEquiv _ e
  let R : ModuleCat.{u} ModTwo.{u} := ModuleCat.of ModTwo.{u} ModTwo.{u}
  let f := (TopCat.of Y).singularHomology₀Iso R ≪≫
    ModuleCat.coprodIsoDirectSum (fun _ : ZerothHomotopy Y ↦ R)
  refine f.toLinearEquiv.finrank_eq.trans ?_
  change Module.finrank ModTwo.{u} (DirectSum (ZerothHomotopy Y) (fun _ ↦ ModTwo.{u})) = _
  rw [Module.finrank_directSum, Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

-- Finiteness in degree one ensures that zero finrank really implies vanishing.
private theorem subsingleton_homology_of_euler_eq_card (Y : Type u) [TopologicalSpace Y]
    [LocallyPathConnectedSpace Y] [Finite (ConnectedComponents Y)]
    [Module.Finite ModTwo.{u} (homology 1 Y)]
    (hχ : materialEulerCharacteristic Y = Nat.card (ConnectedComponents Y))
    (hh : ∀ n, 2 ≤ n → Subsingleton (homology n Y)) :
    ∀ n, n ≠ 0 → Subsingleton (homology n Y) := by
  intro n hn
  by_cases h : n = 1
  · subst n
    apply (Module.finrank_zero_iff (R := ModTwo.{u})).mp
    change GradedObject.eulerChar (ComplexShape.down ℕ) (fun n ↦ homology n Y) = _ at hχ
    rw [GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ {0, 1}] at hχ
    · simp [ComplexShape.χ, finrank_homology_zero_eq_card] at hχ
      exact hχ
    rw [GradedObject.finrankSupport_subset_iff]
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi
    have := hh i (by omega)
    exact Module.finrank_zero_of_subsingleton
  exact hh n (by omega)

private theorem euler_eq_one_of_subsingleton_homology (Y : Type u) [TopologicalSpace Y]
    [PathConnectedSpace Y] (hh : ∀ n, n ≠ 0 → Subsingleton (homology n Y)) :
    materialEulerCharacteristic Y = 1 := by
  change GradedObject.eulerChar (ComplexShape.down ℕ) (fun n ↦ homology n Y) = 1
  rw [GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ {0}]
  · have hz := (asIso ((TopCat.of Y).singularHomology₀ε
      (ModuleCat.of ModTwo.{u} ModTwo.{u}))).toLinearEquiv.finrank_eq
    simpa [ComplexShape.χ, homology] using hz
  rw [GradedObject.finrankSupport_subset_iff]
  intro i hi
  have := hh i (by simpa using hi)
  exact Module.finrank_zero_of_subsingleton

private theorem subsingleton_homology_of_homotopy_retract {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] (ι : C(Y, Z)) (r : C(Z, Y))
    (h : (r.comp ι).Homotopic (ContinuousMap.id Y)) (n : ℕ)
    [Subsingleton (homology n Z)] : Subsingleton (homology n Y) := by
  let F := (singularHomologyFunctor (ModuleCat.{u} ModTwo.{u}) n).obj
    (ModuleCat.of ModTwo.{u} ModTwo.{u})
  have hh : TopCat.Homotopy (TopCat.ofHom ι ≫ TopCat.ofHom r) (𝟙 (TopCat.of Y)) := h.some
  have hid : F.map (TopCat.ofHom ι) ≫ F.map (TopCat.ofHom r) = 𝟙 (F.obj (TopCat.of Y)) := by
    rw [← F.map_comp]
    exact (hh.congr_homologyMap_singularChainComplexFunctor _ n).trans (F.map_id _)
  have hsurj : Surjective (F.map (TopCat.ofHom r)) := by
    intro z
    refine ⟨F.map (TopCat.ofHom ι) z, ?_⟩
    exact congrArg (fun f : homology n Y ⟶ homology n Y ↦ f z) hid
  exact hsurj.subsingleton

variable {X : Type u} [TopologicalSpace X] {A B : Set X} {m : ℕ}

private theorem subsingleton_homology_component [LocallyConnectedSpace A]
    (c : ConnectedComponents A) (n : ℕ) [Subsingleton (homology n A)] :
    Subsingleton (homology n (materialComponent c)) := by
  classical
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [materialComponent, connectedComponents_preimage_singleton]
  let C : Set X := Subtype.val '' connectedComponent x
  have hC : C ⊆ A := by rintro _ ⟨p, _, rfl⟩; exact p.property
  -- Collapse the other components to x. The component of x is clopen in A.
  let f (y : A) := if y ∈ connectedComponent x then y.val else x.val
  have hf : Continuous f := by
    refine Continuous.if (p := fun y ↦ y ∈ connectedComponent x) ?_
      continuous_subtype_val continuous_const
    change ∀ y ∈ frontier (connectedComponent x), y.val = x.val
    rw [isClopen_connectedComponent.frontier_eq]
    simp
  have hm (y : A) : f y ∈ C := by
    by_cases hy : y ∈ connectedComponent x
    · exact ⟨y, hy, (ite_eq_left hy).symm⟩
    exact ⟨x, mem_connectedComponent, (ite_eq_right hy).symm⟩
  let r : C(A, C) := ⟨fun y ↦ ⟨f y, hm y⟩, hf.subtype_mk hm⟩
  have hid : r.comp (ContinuousMap.inclusion hC) = ContinuousMap.id C := by
    ext y
    have hy : inclusion hC y ∈ connectedComponent x :=
      Subtype.val_injective.mem_set_image.mp y.property
    exact ite_eq_left hy
  apply subsingleton_homology_of_homotopy_retract (ContinuousMap.inclusion hC) r _ n
  rw [hid]

variable [ChartedSpace Plane X]

private theorem HasMaterialCutTopology.locallyPathConnectedSpace (h : HasMaterialCutTopology A B m) :
    LocallyPathConnectedSpace A := by
  obtain ⟨T, rfl, _⟩ := h.1
  let _ := T.atlas
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) T.carrier

private theorem subsingleton_homology_ge_two [T2Space X] (T : CompactSmoothSubsurface X ∞)
    (hB : ∀ x : T.carrier, x ∈ T.boundary ↔ x.val ∈ B)
    (i : B ⊆ T.carrier) (hi : Surjective (continuous_inclusion i).connectedComponentsMap)
    (n : ℕ) (hn : 2 ≤ n) : Subsingleton (homology n T.carrier) := by
  let U : TopologicalSpace.Opens X :=
    ⟨T.carrier \ T.ambientBoundary, isOpen_carrier_sdiff_ambientBoundary T⟩
  have j : (U : Set X) ⊆ T.carrier := sdiff_subset
  have hU : ∀ x : U, ¬ IsCompact (connectedComponent x) := by
    let _ := ChartedSpace.locallyConnectedSpace Plane U
    intro x hx
    -- A compact interior component would be clopen in the whole cut.
    have hc : IsClopen (inclusion j '' connectedComponent x) :=
      ⟨(hx.image (continuous_inclusion j)).isClosed,
        U.isOpen.isOpenMap_inclusion j _ isOpen_connectedComponent⟩
    obtain ⟨d, hd⟩ := hi (ConnectedComponents.mk (inclusion j x))
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe d
    have hb : inclusion i b ∈ connectedComponent (inclusion j x) :=
      ConnectedComponents.coe_eq_coe'.mp hd
    obtain ⟨y, _, hy⟩ := hc.connectedComponent_subset ⟨x, mem_connectedComponent, rfl⟩ hb
    exact y.property.2 ⟨inclusion i b, (hB _).mpr b.property, congrArg Subtype.val hy.symm⟩
  have : Subsingleton (homology n U) := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularHomology_of_forall_not_isCompact_connectedComponent
      (ModuleCat.of ModTwo.{u} ModTwo.{u}) (E := Plane) (by simp [Module.finrank_prod]) hU hn)
  obtain ⟨K, r, _, hK, hr, _, g, hg, hgid⟩ :=
    exists_compact_retract_interior_of_compactSmoothSubsurface T
  let f : C(T.carrier, U) := ⟨inclusion hK ∘ r, (continuous_inclusion hK).comp hr⟩
  have hfg : (ContinuousMap.inclusion j).comp f = g := by
    ext x
    exact (hg x).symm
  apply subsingleton_homology_of_homotopy_retract f (ContinuousMap.inclusion j) _ n
  rwa [hfg]

private theorem HasMaterialCutTopology.subsingleton_homology [T2Space X] [IsManifold IP ∞ X]
    (h : HasMaterialCutTopology A B m) :
    ∀ n, n ≠ 0 → Subsingleton (homology n A) := by
  have := h.locallyPathConnectedSpace
  obtain ⟨⟨T, rfl, hB⟩, hf, _, hc, _, hχ, i, hi⟩ := h
  have : Module.Finite ModTwo.{u} (homology 1 T.carrier) :=
    (finite_and_subsingleton_singularHomology_of_compactSmoothSubsurface T 1).1
  exact subsingleton_homology_of_euler_eq_card T.carrier (by rw [hc, hχ])
    (subsingleton_homology_ge_two T hB i hi.2)

/-- A component of a material cut is compact in the ambient surface. -/
public theorem HasMaterialCutTopology.isCompact_materialComponent
    (h : HasMaterialCutTopology A B m) (c : ConnectedComponents A) :
    IsCompact (materialComponent c) := by
  obtain ⟨T, rfl, _⟩ := h.1
  have : CompactSpace T.carrier := isCompact_iff_compactSpace.mp T.isCompact_carrier
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [materialComponent, connectedComponents_preimage_singleton]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

/-- The half-plane charts make each connected component path connected. -/
public theorem HasMaterialCutTopology.isPathConnected_materialComponent
    (h : HasMaterialCutTopology A B m) (c : ConnectedComponents A) :
    IsPathConnected (materialComponent c) := by
  have := h.locallyPathConnectedSpace
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [materialComponent, connectedComponents_preimage_singleton, ← pathComponent_eq_connectedComponent]
  exact isPathConnected_pathComponent.image continuous_subtype_val

/-- Each material component meets the prescribed boundary in a single connected component. -/
public theorem HasMaterialCutTopology.isConnected_materialComponent_inter
    (h : HasMaterialCutTopology A B m) (c : ConnectedComponents A) :
    _root_.IsConnected (materialComponent c ∩ B) := by
  obtain ⟨_, _, _, _, _, _, i, hi⟩ := h
  obtain ⟨d, hd⟩ := hi.2 c
  have he : materialComponent c ∩ B = materialComponent d := by
    ext x
    constructor
    · rintro ⟨hx, hb⟩
      rw [component_mem _ hb]
      apply hi.1
      exact ((component_mem _ (i hb)).mp hx).trans hd.symm
    intro hx
    have hb : x ∈ B := by obtain ⟨b, _, rfl⟩ := hx; exact b.property
    refine ⟨(component_mem _ (i hb)).mpr ?_, hb⟩
    exact (congrArg (continuous_inclusion i).connectedComponentsMap
      ((component_mem _ hb).mp hx)).trans hd
  obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe d
  rw [he, materialComponent, connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

/-- Equality of the total Euler characteristic and the number of components
forces Euler characteristic one on every component of a material cut. -/
public theorem HasMaterialCutTopology.materialEulerCharacteristic_materialComponent
    [T2Space X] [IsManifold IP ∞ X] (h : HasMaterialCutTopology A B m)
    (c : ConnectedComponents A) : materialEulerCharacteristic (materialComponent c) = 1 := by
  have := h.locallyPathConnectedSpace
  have := isPathConnected_iff_pathConnectedSpace.mp (h.isPathConnected_materialComponent c)
  apply euler_eq_one_of_subsingleton_homology
  intro n hn
  have := h.subsingleton_homology n hn
  exact subsingleton_homology_component c n

private theorem contMDiff_transport {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (c : ChartedSpace (EuclideanHalfSpace 2) Z) :
    letI := c
    letI := chartedSpaceOfHomeomorph e c
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e := by
  let _ := c
  let _ := chartedSpaceOfHomeomorph e c
  intro y
  rw [contMDiffAt_iff]
  refine ⟨e.continuous.continuousAt, ?_⟩
  have he : e ∘ (extChartAt (𝓡∂ 2) y).symm = (extChartAt (𝓡∂ 2) (e y)).symm := by
    funext z
    exact e.apply_symm_apply _
  rw [he]
  exact (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓡∂ 2) (n := ∞) (x := e y))).2

private theorem HasMaterialCutTopology.exists_subsurface_component
    (h : HasMaterialCutTopology A B m) (c : ConnectedComponents A) :
    ∃ P : CompactSmoothSubsurface X ∞, P.carrier = materialComponent c ∧
      ∀ z : P.carrier, z ∈ P.boundary ↔ z.val ∈ materialComponent c ∩ B := by
  have hc := h.isCompact_materialComponent c
  have := h.locallyPathConnectedSpace
  obtain ⟨T, rfl, hB⟩ := h.1
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [materialComponent, connectedComponents_preimage_singleton] at hc ⊢
  let _ := T.atlas
  let _ : IsManifold (𝓡∂ 2) ∞ T.carrier := T.isManifold_carrier
  let U : TopologicalSpace.Opens T.carrier := ⟨connectedComponent x, isOpen_connectedComponent⟩
  let D := (Subtype.val : T.carrier → X) '' (U : Set T.carrier)
  let e : D ≃ₜ U := (IsEmbedding.subtypeVal.homeomorphImage (U : Set T.carrier)).symm
  have he (y : D) : (e y).val.val = y.val := congrArg Subtype.val (e.symm_apply_apply y)
  let a : ChartedSpace (EuclideanHalfSpace 2) U := inferInstance
  let _ := chartedSpaceOfHomeomorph e a
  have hm : IsManifold (𝓡∂ 2) ∞ D := isManifold_of_homeomorph _ _ e a inferInstance
  have hs : ContMDiff (𝓡∂ 2) IP ∞ (Subtype.val : D → X) := by
    have hcomp := T.smooth_inclusion.comp
      ((contMDiff_subtype_val (U := U)).comp (contMDiff_transport e a))
    exact (show (Subtype.val : D → X) = Subtype.val ∘ Subtype.val ∘ e from
      funext fun y ↦ (he y).symm).symm ▸ hcomp
  have hl : LocallyConnectedSpace ((𝓡∂ 2).boundary D) := by
    have : LocallyConnectedSpace ((𝓡∂ 2).boundary T.carrier) := T.locallyConnected_boundary
    have : LocallyConnectedSpace ((𝓡∂ 2).boundary U) := by
      rw [ModelWithCorners.boundary_open]
      exact (U.isOpen.isOpenEmbedding_subtypeVal.restrictPreimage _).locallyConnectedSpace
    exact (boundaryHomeomorph_of_homeomorph e a).locallyConnectedSpace
  refine ⟨⟨D, hc, chartedSpaceOfHomeomorph e a, hm, hs, hl⟩, rfl, fun y ↦ ?_⟩
  change y ∈ (𝓡∂ 2).boundary D ↔ y.val ∈ D ∩ B
  rw [mem_inter_iff, and_iff_right y.property, mem_boundary_chartedSpaceOfHomeomorph e a y]
  rw [ModelWithCorners.boundary_open, mem_preimage]
  exact (hB (e y).val).trans (by rw [he])

/-- Restricting the smooth subsurface to a component gives a cut with one
component, one boundary component, and Euler characteristic one. -/
public theorem HasMaterialCutTopology.materialComponent_cut [T2Space X] [IsManifold IP ∞ X]
    (h : HasMaterialCutTopology A B m) (c : ConnectedComponents A) :
    HasMaterialCutTopology (materialComponent c) (materialComponent c ∩ B) 1 := by
  have := isConnected_iff_connectedSpace.mp (h.isPathConnected_materialComponent c).isConnected
  have := isConnected_iff_connectedSpace.mp (h.isConnected_materialComponent_inter c)
  refine ⟨h.exists_subsurface_component c, inferInstance, inferInstance,
    Nat.card_unique, Nat.card_unique, ?_, inter_subset_left, ?_⟩
  · simpa using h.materialEulerCharacteristic_materialComponent c
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦
    ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
