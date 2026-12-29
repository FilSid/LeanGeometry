module

public import LeanGeometry.Geometry.Kahler.PrimitiveBall

/-! # Gluing projected measure equalities on the regular locus

Countably many regular balls with sections suffice. Countability is
needed only upstairs, even for a quotient with no countable basis.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff Topology

variable {n m d r : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    [SecondCountableTopology X] {π : X → Y} {i : Y → Fin m → ℂ}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d

/-- Testing two measures on all regular balls with a holomorphic section
gives equality on the whole regular locus. -/
theorem restrict_regularValues_eq_of_balls
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (hπ : IsProperMap π) (honto : Function.Surjective π) (hi : Continuous i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    [MeasurableSpace Y] (μ ν : Measure Y)
    (h : ∀ (g : OpenPartialHomeomorph Y V(d)) (B : Opens E)
      (e : Chart n X) (R : V(d) → V(n)),
        (∃ y δ, 0 < δ ∧ (B : Set E) = Metric.ball y δ) →
        (∀ y ∈ B, let z := (euclideanModelEquiv d).symm y
          z ∈ g.target ∧ g.symm z ∈ regularValues n d π i ∧ IsEmbeddedChartAt i g (g.symm z) ∧
          R z ∈ e.val.target ∧ ContDiffAt ℂ ω R z ∧ π (e.val.symm (R z)) = g.symm z) →
        let D := g.source ∩ g ⁻¹' ((euclideanModelEquiv d) ⁻¹' (B : Set _))
        μ.restrict D = ν.restrict D) :
    μ.restrict (regularValues n d π i) = ν.restrict (regularValues n d π i) := by
  let S := regularValues n d π i
  have hloc (y : S) : ∃ D : Set Y, IsOpen D ∧ y.val ∈ D ∧ D ⊆ S ∧ μ.restrict D = ν.restrict D := by
    obtain ⟨x,hx⟩ := honto y.val
    have hx' : π x ∈ S := hx.symm ▸ y.property
    obtain ⟨g,hg⟩ := hx'.1
    let e := achart V(n) x
    obtain ⟨B,U,R,hxU,_,_,_,⟨δ,hδ,hB⟩,hU,hreg,_⟩ :=
      exists_regular_inverse_ball σ hπ hi hh e (mem_chart_source _ _) hg hx'
    let D := g.source ∩ g ⁻¹' ((euclideanModelEquiv d) ⁻¹' (B : Set _))
    refine ⟨D,g.isOpen_inter_preimage (B.isOpen.preimage (euclideanModelEquiv d).continuous),
      hx ▸ (show π x ∈ D from (hU x).mp hxU),?_,h g B e R ⟨_,δ,hδ,hB⟩ hreg⟩
    rintro y' ⟨hy,hB'⟩
    have h' := (hreg (q (g y')) hB').2.1
    rwa [(euclideanModelEquiv d).symm_apply_apply,g.left_inv hy] at h'
  choose D hD hy hsub heq using hloc
  obtain ⟨s,hs,he⟩ := isOpen_iUnion_countable (fun y : S ↦ π ⁻¹' D y)
    (fun y ↦ (hD y).preimage hπ.continuous)
  have : Countable s := hs.to_subtype
  have hcov : (⋃ y : s, D y.val) = S := by
    have hfull : (⋃ y : S, D y) = S :=
      Subset.antisymm (iUnion_subset hsub) (fun y h ↦ mem_iUnion.mpr ⟨⟨y,h⟩,hy _⟩)
    apply honto.preimage_injective
    rw [preimage_iUnion,iUnion_subtype,he,← preimage_iUnion,hfull]
  rw [← show (⋃ y : s, D y.val) = regularValues n d π i from hcov]
  exact Measure.restrict_iUnion_congr.mpr (fun y : s ↦ heq y.val)

end LeanGeometry.Kahler
