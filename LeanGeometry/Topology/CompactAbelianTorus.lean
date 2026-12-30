module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Lie.Subgroup.Torus
import TauCeti.RepresentationTheory.Compact.RepresentativeDensity
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-! # Compact connected abelian groups without small subgroups

Peter–Weyl separation and compactness give finitely many real representations whose
common kernel lies in a prescribed identity neighborhood. With no small subgroups the
resulting representation is faithful. Only the group of units of the finite product of
endomorphism algebras needs an ambient Lie structure.
-/

public section
namespace LeanGeometry

open Set
open scoped Manifold ContDiff Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [ConnectedSpace G] [IsMulCommutative G]

private theorem exists_pi_circle_of_injective_hom
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    (φ : G →* A) (hc : Continuous φ) (hi : Function.Injective φ) :
    ∃ n : ℕ, Nonempty (G ≃ₜ* (Fin n → Circle)) := by
  let := FiniteDimensional.completeSpace ℝ A
  have hc' : Continuous φ.toHomUnits :=
    Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr hc
  have hi' : Function.Injective φ.toHomUnits := fun _ _ h ↦ hi (congrArg Units.val h)
  let ψ : G →ₜ* Aˣ := ⟨φ.toHomUnits, hc'⟩
  have ht : TauCeti.Lie.IsTorus φ.toHomUnits.range := by
    refine ⟨isCompact_range hc', isConnected_range hc', ?_⟩
    rw [MonoidHom.range_eq_map]
    infer_instance
  obtain ⟨e⟩ := ht.nonempty_continuousMulEquiv_pi_circle (I := 𝓘(ℝ, A))
  exact ⟨_, ⟨(ψ.equivRangeOfIsEmbedding (hc'.isClosedEmbedding hi').isEmbedding).trans e⟩⟩

/-- A compact connected abelian Hausdorff topological group with no small subgroups is
isomorphic as a topological group to a finite product of circles. -/
theorem exists_continuousMulEquiv_pi_circle_of_no_small_subgroups
    [IsTopologicalGroup G] [T2Space G]
    (hn : ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥) :
    ∃ n : ℕ, Nonempty (G ≃ₜ* (Fin n → Circle)) := by
  obtain ⟨U, hU, h⟩ := hn
  let K := (interior U)ᶜ
  have hK : IsCompact K := isOpen_interior.isClosed_compl.isCompact
  have hne (x : K) : (x : G) ≠ 1 := fun hx ↦
    x.property (hx.symm ▸ mem_interior_iff_mem_nhds.mpr hU)
  choose n π hc hπ using fun x : K ↦
    TauCeti.exists_contRepresentation_apply_ne (𝕜 := ℝ) (x : G) 1 (hne x)
  let V (x : K) := {g : G | π x g ≠ π x 1}
  have hopen (x : K) : IsOpen (V x) := isOpen_ne_fun (hc x) continuous_const
  have hcover : K ⊆ ⋃ x, V x := fun g hg ↦ mem_iUnion.mpr ⟨⟨g, hg⟩, hπ ⟨g, hg⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hopen hcover
  let E (x : K) := EuclideanSpace ℝ (Fin (n x))
  let A := ∀ i : s, E i.val →L[ℝ] E i.val
  let φ : G →* A := MonoidHom.pi fun i : s ↦ (π i.val).toMonoidHom
  have hcont : Continuous φ := continuous_pi fun i ↦ hc i.val
  apply exists_pi_circle_of_injective_hom φ hcont
  apply φ.ker_eq_bot_iff.mp
  apply h
  intro g hg
  by_contra hgu
  have hgK : g ∈ K := fun hg' ↦ hgu (interior_subset hg')
  obtain ⟨x, hx, hxg⟩ := mem_iUnion₂.mp (hs hgK)
  have heq : φ g = φ 1 := (MonoidHom.mem_ker.mp hg).trans φ.map_one.symm
  exact hxg (congrFun heq ⟨x, hx⟩)

end LeanGeometry
