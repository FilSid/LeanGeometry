module

public import LeanGeometry.Ilmanen1995.RegularCutBoundary
public import LeanGeometry.Ilmanen1995.GenusComparison
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Intrinsic Euler defect of compact material subsurfaces

The Euler characteristic is computed by singular homology of the material
subtype. The boundary term counts connected components of the actual
manifold boundary. The signed defect is twice the capped genus convention in
Ilmanen's equation (9). Taking twice the genus retains the half-integral
values for nonorientable components.

The extended genus is an exhaustion-free supremum over compact subsurfaces
contained in the given material region. A disconnected compact subsurface
contributes its total defect in one term. Regular radius cuts supply such
subsurfaces directly.
-/

namespace LeanGeometry.Ilmanen1995

open AlgebraicTopology CategoryTheory Set
open scoped ContDiff Manifold Topology

universe u

local notation "Plane" => ℝ × ℝ

/-- A compact material subset with a smooth two-dimensional manifold
structure up to its boundary and a smooth inclusion. Its boundary has the
subspace topology, with locally connected neighborhoods as for a smooth
compact one-dimensional manifold. -/
public structure CompactSmoothSubsurface (M : Type u) [TopologicalSpace M]
    [ChartedSpace Plane M] (n : ℕ∞ω) where
  carrier : Set M
  isCompact_carrier : IsCompact carrier
  atlas : ChartedSpace (EuclideanHalfSpace 2) carrier
  isManifold_carrier : letI := atlas; IsManifold (𝓡∂ 2) n carrier
  smooth_inclusion : letI := atlas; ContMDiff (𝓡∂ 2) 𝓘(ℝ, Plane) n (Subtype.val : carrier → M)
  locallyConnected_boundary : letI := atlas; LocallyConnectedSpace ((𝓡∂ 2).boundary carrier)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {n : ℕ∞ω}

/-- The material boundary, with its subtype topology. -/
@[expose] public noncomputable def CompactSmoothSubsurface.boundary (S : CompactSmoothSubsurface M n) :
    Set S.carrier :=
  let := S.atlas
  (𝓡∂ 2).boundary S.carrier

/-- Compactness of the actual material boundary. -/
public theorem CompactSmoothSubsurface.isCompact_boundary (S : CompactSmoothSubsurface M n) (hn : n ≠ 0) :
    IsCompact S.boundary := by
  let := S.atlas
  let : IsManifold (𝓡∂ 2) n S.carrier := S.isManifold_carrier
  let : CompactSpace S.carrier := isCompact_iff_compactSpace.mp S.isCompact_carrier
  exact ((𝓡∂ 2).isClosed_boundary hn).isCompact

/-- A compact material subsurface has finitely many components. -/
public theorem CompactSmoothSubsurface.finite_components (S : CompactSmoothSubsurface M n) :
    Finite (ConnectedComponents S.carrier) := by
  let := S.atlas
  let : CompactSpace S.carrier := isCompact_iff_compactSpace.mp S.isCompact_carrier
  let := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S.carrier
  infer_instance

/-- The material boundary of a compact subsurface has finitely many
components. -/
public theorem CompactSmoothSubsurface.finite_boundaryComponents
    (S : CompactSmoothSubsurface M n) (hn : n ≠ 0) :
    Finite (ConnectedComponents S.boundary) := by
  let : CompactSpace S.boundary := isCompact_iff_compactSpace.mp (S.isCompact_boundary hn)
  let : LocallyConnectedSpace S.boundary := S.locallyConnected_boundary
  infer_instance

/-- The singular Euler characteristic, with coefficients in the two-element
field. The lift places the coefficient category in the material universe. -/
@[expose] public noncomputable def materialEulerCharacteristic (X : Type u) [TopologicalSpace X] : ℤ :=
  GradedObject.eulerChar (ComplexShape.down ℕ)
    (fun k ↦ ((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} (ZMod 2))) k).obj
      (ModuleCat.of (ULift.{u} (ZMod 2)) (ULift.{u} (ZMod 2)))).obj (TopCat.of X))

/-- Material Euler characteristic is invariant under homotopy equivalence. -/
public theorem materialEulerCharacteristic_eq_of_homotopyEquiv {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    materialEulerCharacteristic X = materialEulerCharacteristic Y := by
  unfold materialEulerCharacteristic GradedObject.eulerChar
  apply finsum_congr
  intro k
  let G := (singularHomologyFunctor (ModuleCat.{u} (ULift.{u} (ZMod 2))) k).obj
    (ModuleCat.of (ULift.{u} (ZMod 2)) (ULift.{u} (ZMod 2)))
  let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom e.toFun
  let g : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom e.invFun
  have hfg : TopCat.Homotopy (f ≫ g) (𝟙 _) := e.left_inv.some
  have hgf : TopCat.Homotopy (g ≫ f) (𝟙 _) := e.right_inv.some
  let iso : G.obj (TopCat.of X) ≅ G.obj (TopCat.of Y) := {
    hom := G.map f
    inv := G.map g
    hom_inv_id := by
      rw [← G.map_comp]
      exact (hfg.congr_homologyMap_singularChainComplexFunctor _ k).trans (G.map_id _)
    inv_hom_id := by
      rw [← G.map_comp]
      exact (hgf.congr_homologyMap_singularChainComplexFunctor _ k).trans (G.map_id _) }
  rw [iso.toLinearEquiv.finrank_eq]

/-- Material Euler characteristic is invariant under homeomorphisms. -/
public theorem materialEulerCharacteristic_congr {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    materialEulerCharacteristic X = materialEulerCharacteristic Y :=
  materialEulerCharacteristic_eq_of_homotopyEquiv e.toHomotopyEquiv

/-- A contractible carrier has Euler characteristic one. In particular this
computes the Euler number of the closed material disk. -/
public theorem materialEulerCharacteristic_of_contractible (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] : materialEulerCharacteristic X = 1 := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv X (PUnit : Type u)
  rw [materialEulerCharacteristic_eq_of_homotopyEquiv e]
  let k := ULift.{u} (ZMod 2)
  let G (n : ℕ) := (singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)
  let pt := TopCat.of (PUnit : Type u)
  change GradedObject.eulerChar (ComplexShape.down ℕ) (fun n ↦ (G n).obj pt) = 1
  rw [GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ {0}]
  · have hz := (asIso (pt.singularHomology₀ε (ModuleCat.of k k))).toLinearEquiv.finrank_eq
    simpa [ComplexShape.χ, G] using hz
  · rw [GradedObject.finrankSupport_subset_iff]
    intro n hn
    have hn' : n ≠ 0 := by simpa only [Finset.mem_coe, Finset.mem_singleton] using hn
    have hz := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} k) n (ModuleCat.of k k) pt hn'
    let : Subsingleton ((G n).obj pt) := ModuleCat.subsingleton_of_isZero hz
    exact Module.finrank_zero_of_subsingleton

/-- Twice the signed Euler defect. The term minus the boundary count is the
Euler correction for attaching a disk to each of the boundary circles. -/
@[expose] public noncomputable def CompactSmoothSubsurface.twiceEulerDefect (S : CompactSmoothSubsurface M n) : ℤ :=
  2 * Nat.card (ConnectedComponents S.carrier) - Nat.card (ConnectedComponents S.boundary) -
    materialEulerCharacteristic S.carrier

/-- The signed defect is exactly twice the rational genus expression
used by the Gauss–Bonnet estimate. -/
public theorem CompactSmoothSubsurface.twiceEulerDefect_eq_two_mul_cappedGenusDefect
    (S : CompactSmoothSubsurface M n) :
    (S.twiceEulerDefect : ℚ) = 2 * cappedGenusDefect (Nat.card (ConnectedComponents S.carrier))
      (Nat.card (ConnectedComponents S.boundary)) (materialEulerCharacteristic S.carrier) := by
  push_cast [CompactSmoothSubsurface.twiceEulerDefect]
  unfold cappedGenusDefect
  ring

/-- The empty boundary contributes zero, so the closed case uses the
ordinary Euler defect of the actual compact carrier. -/
public theorem CompactSmoothSubsurface.twiceEulerDefect_of_empty_boundary
    (S : CompactSmoothSubsurface M n) (h : S.boundary = ∅) :
    S.twiceEulerDefect = 2 * Nat.card (ConnectedComponents S.carrier) -
      materialEulerCharacteristic S.carrier := by
  unfold twiceEulerDefect
  rw [h]
  let : IsEmpty (ConnectedComponents (∅ : Set S.carrier)) := Quotient.instIsEmpty
  simp

/-- For a connected compact subsurface, the component coefficient is two. -/
public theorem CompactSmoothSubsurface.twiceEulerDefect_of_connected
    (S : CompactSmoothSubsurface M n) (h : IsConnected S.carrier) :
    S.twiceEulerDefect = 2 - Nat.card (ConnectedComponents S.boundary) -
      materialEulerCharacteristic S.carrier := by
  let : ConnectedSpace S.carrier := isConnected_iff_connectedSpace.mp h
  simp [CompactSmoothSubsurface.twiceEulerDefect]

/-- A contractible compact carrier with connected manifold boundary has
zero capped Euler defect. -/
public theorem CompactSmoothSubsurface.twiceEulerDefect_eq_zero_of_contractible
    (S : CompactSmoothSubsurface M n) [ContractibleSpace S.carrier]
    (hB : IsConnected S.boundary) : S.twiceEulerDefect = 0 := by
  let : ConnectedSpace S.boundary := isConnected_iff_connectedSpace.mp hB
  simp [CompactSmoothSubsurface.twiceEulerDefect, materialEulerCharacteristic_of_contractible]

/-- Extended twice-genus, obtained by taking a supremum of the capped
Euler defects of actual compact subsurfaces in the material region. The
positive part embeds their signed defects into the extended naturals. -/
@[expose] public noncomputable def materialTwiceCappedGenus (n : ℕ∞ω) (U : Set M) : ℕ∞ :=
  ⨆ S : {S : CompactSmoothSubsurface M n // S.carrier ⊆ U},
    (S.val.twiceEulerDefect.toNat : ℕ∞)

/-- Finite genus is equivalent to a single finite bound for the signed
defects on all compact subsurfaces of the region. -/
public theorem materialTwiceCappedGenus_le_nat_iff (U : Set M) (G : ℕ) :
    materialTwiceCappedGenus n U ≤ (G : ℕ∞) ↔
      ∀ S : CompactSmoothSubsurface M n, S.carrier ⊆ U → S.twiceEulerDefect ≤ (G : ℤ) := by
  unfold materialTwiceCappedGenus
  simp only [iSup_le_iff, ENat.natCast_le_natCast, Int.toNat_le, Subtype.forall]

/-- A material genus bound is monotone under inclusion of regions. -/
public theorem materialTwiceCappedGenus_mono {U V : Set M} (h : U ⊆ V) :
    materialTwiceCappedGenus n U ≤ materialTwiceCappedGenus n V := by
  unfold materialTwiceCappedGenus
  exact iSup_le fun S ↦ le_iSup_of_le ⟨S.val, S.property.trans h⟩ le_rfl

omit [ChartedSpace Plane M] in
/-- Every compact subset contained in an increasing open exhaustion is
contained in one of its stages. -/
public theorem exists_subset_stage_of_isCompact {K : Set M} (hK : IsCompact K)
    (U : ℕ → Set M) (hU : Monotone U) (hOpen : ∀ i, IsOpen (U i))
    (hSub : K ⊆ ⋃ i, U i) : ∃ i, K ⊆ U i := by
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover U hOpen hSub
  refine ⟨I.sup id, fun x hx ↦ ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hI hx)
  exact hU (Finset.le_sup (f := id) hi) hxi

/-- The intrinsic genus bound over an increasing open exhaustion is
exactly the supremum of the genus bounds over its stages. Compact
subsurfaces, including disconnected ones, are contained in a single stage. -/
public theorem materialTwiceCappedGenus_iUnion_of_monotone (U : ℕ → Set M)
    (hU : Monotone U) (hOpen : ∀ i, IsOpen (U i)) :
    materialTwiceCappedGenus n (⋃ i, U i) = ⨆ i, materialTwiceCappedGenus n (U i) := by
  apply le_antisymm
  · unfold materialTwiceCappedGenus
    refine iSup_le fun S ↦ ?_
    obtain ⟨i, hi⟩ := exists_subset_stage_of_isCompact S.val.isCompact_carrier U hU hOpen S.property
    exact le_iSup_of_le i (le_iSup_of_le ⟨S.val, hi⟩ le_rfl)
  · exact iSup_le fun i ↦ materialTwiceCappedGenus_mono (subset_iUnion U i)

/-- Finite genus holds precisely when some integer bound works uniformly
on all compact subsurfaces. -/
public theorem materialTwiceCappedGenus_ne_top_iff (U : Set M) :
    materialTwiceCappedGenus n U ≠ ⊤ ↔
      ∃ G : ℕ, ∀ S : CompactSmoothSubsurface M n, S.carrier ⊆ U → S.twiceEulerDefect ≤ (G : ℤ) := by
  simp only [← materialTwiceCappedGenus_le_nat_iff]
  constructor
  · intro h
    exact ⟨_, (ENat.natCast_toNat h).ge⟩
  · rintro ⟨G, hG⟩ heq
    rw [heq, top_le_iff] at hG
    exact ENat.natCast_ne_top G hG

/-- A homeomorphism induces a homeomorphism on connected components. -/
public def connectedComponentsHomeomorph {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ConnectedComponents X ≃ₜ ConnectedComponents Y := by
  apply Homeomorph.Quotient.congr e
  intro a b
  change connectedComponent a = connectedComponent b ↔ connectedComponent (e a) = connectedComponent (e b)
  simp only [connectedComponent_eq_iff_mem]
  exact ⟨fun h ↦ e.continuous.mapsTo_connectedComponent b h, fun h ↦ by
    simpa only [Homeomorph.symm_apply_apply] using e.symm.continuous.mapsTo_connectedComponent (e b) h⟩

/-- The entire carrier of a compact smooth material surface is one
admissible compact subsurface. The constant regular cut gives the correct
empty boundary, and the carrier homeomorphism preserves its Euler
characteristic and number of components. -/
public theorem exists_compactSmoothSubsurface_closed (hn : n ≠ 0) [IsManifold 𝓘(ℝ, Plane) n M]
    [CompactSpace M] :
    ∃ S : CompactSmoothSubsurface M n, S.carrier = univ ∧ S.boundary = ∅ ∧
      S.twiceEulerDefect = 2 * Nat.card (ConnectedComponents M) - materialEulerCharacteristic M := by
  let P : Set M := {p ∈ (univ : Set M) | (0 : ℝ) ≤ 1}
  have hP : P = univ := by simp [P]
  have hρ : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) n (fun _ : M ↦ (0 : ℝ)) univ := contMDiffOn_const
  obtain ⟨A, hA, hI, hB⟩ := exists_isManifold_regular_sublevel hn isOpen_univ hρ
    (r := 1) (fun _ _ h ↦ (zero_ne_one h).elim)
  let := A
  have hEmpty : (𝓡∂ 2).boundary P = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun p hp ↦ zero_ne_one ((hB p).mp hp)
  have hLC : LocallyConnectedSpace ((𝓡∂ 2).boundary P) := by
    rw [hEmpty]
    exact ⟨fun p ↦ p.property.elim⟩
  have hK : IsCompact P := hP.symm ▸ isCompact_univ
  let S : CompactSmoothSubsurface M n := ⟨P, hK, A, hA, hI, hLC⟩
  refine ⟨S, hP, hEmpty, ?_⟩
  let e := (Homeomorph.setCongr hP).trans (Homeomorph.Set.univ M)
  have hc := Nat.card_congr (connectedComponentsHomeomorph e).toEquiv
  have hχ := materialEulerCharacteristic_congr e
  rw [S.twiceEulerDefect_of_empty_boundary hEmpty]
  change 2 * Nat.card (ConnectedComponents P) - materialEulerCharacteristic P = _
  rw [hc, hχ]

/-- Every compact cut inside a material region contributes its actual
capped Euler defect to the finite genus bound of the region. -/
public theorem CompactSmoothSubsurface.cappedGenusDefect_le_of_materialTwiceCappedGenus_le
    (S : CompactSmoothSubsurface M n) {U : Set M} (hSU : S.carrier ⊆ U) {G : ℕ}
    (hG : materialTwiceCappedGenus n U ≤ (G : ℕ∞)) :
    cappedGenusDefect (Nat.card (ConnectedComponents S.carrier))
      (Nat.card (ConnectedComponents S.boundary)) (materialEulerCharacteristic S.carrier) ≤
      (G : ℚ) / 2 := by
  have h := (materialTwiceCappedGenus_le_nat_iff U G).mp hG S hSU
  have h' : (S.twiceEulerDefect : ℚ) ≤ G := by exact_mod_cast h
  rw [S.twiceEulerDefect_eq_two_mul_cappedGenusDefect] at h'
  linarith

/-- A positive regular radius below the domain radius produces an actual
compact subsurface. Its typed manifold boundary agrees with the regular
radius level set. -/
public theorem exists_compactSmoothSubsurface_regular_radius_cut (hn : n ≠ 0)
    [IsManifold 𝓘(ℝ, Plane) n M] {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    {x : E} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {F : M → Metric.ball x R} (hF : IsProperMap F)
    (hρ : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) n (fun p ↦ dist (F p : E) x ^ 2))
    (hreg : ∀ p : M, dist (F p : E) x = r →
      mvfderiv 𝓘(ℝ, Plane) (fun q ↦ dist (F q : E) x ^ 2) p ≠ 0) :
    ∃ S : CompactSmoothSubsurface M n,
      S.carrier = (fun p ↦ (F p : E)) ⁻¹' Metric.closedBall x r ∧
        ∀ p : S.carrier, p ∈ S.boundary ↔ dist (F p.val : E) x = r := by
  obtain ⟨hK, A, hAM, hAI, hB⟩ := exists_isManifold_compact_regular_radius_cut hn hr hrR hF hρ hreg
  let := A
  obtain ⟨_, C, _, _, _⟩ := exists_isManifold_compact_regular_cut_boundary hn hr hrR hF hρ hreg hB
  let := C
  exact ⟨⟨_, hK, A, hAM, hAI, ChartedSpace.locallyConnectedSpace ℝ _⟩, rfl, hB⟩

end LeanGeometry.Ilmanen1995
