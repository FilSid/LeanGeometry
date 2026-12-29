module

public import LeanGeometry.Geometry.Kahler.PrimitiveBall

/-! # Geometry of the fibers over a regular coordinate ball -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Function TopologicalSpace
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

variable {n d m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] {π : X → Y} {p : Y → V(m)}

/-- The entire inverse image of a regular coordinate domain gives a
holomorphic submersion to the coordinate vector space. Its fibers are
compact and preconnected, including empty fibers outside the domain. -/
theorem regular_open_fiber_geometry (hπ : IsProperMap π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (hC : ∀ y ∈ regularValues n d π p, IsPreconnected (π ⁻¹' {y}))
    (g : OpenPartialHomeomorph Y V(d)) (B : Opens E(d)) (U : Opens X)
    (hB : ∀ y ∈ B, let v := (euclideanModelEquiv d).symm y
      v ∈ g.target ∧ g.symm v ∈ regularValues n d π p ∧ IsEmbeddedChartAt p g (g.symm v))
    (hU : ∀ x, x ∈ U ↔ π x ∈ g.source ∧ euclideanModelEquiv d (g (π x)) ∈ B) :
    let q := fun x : U ↦ g (π x.val)
    ContMDiff I(n) I(d) ω q ∧ (∀ x, Surjective (mfderiv I(n) I(d) q x)) ∧
      (∀ x, euclideanModelEquiv d (q x) ∈ B) ∧
      ∀ y : E(d), let F := {x : U // q x = (euclideanModelEquiv d).symm y}
        CompactSpace F ∧ PreconnectedSpace F := by
  intro q
  obtain ⟨U', hU', hlocal⟩ := regular_open_preimage hπ hh g B hB
  have he : U' = U := by
    ext x
    exact (hU' x).trans (hU x).symm
  subst U'
  obtain ⟨hqB, hcompact, hqChart⟩ := hlocal
  have hq : ContMDiff I(n) I(d) ω q := by
    intro x
    rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
      contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
    let e := achart V(n) x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    exact (hqChart e _ (e.val.map_source hx)).1
  have hr (x : U) : Surjective (mfderiv I(n) I(d) q x) := by
    let e := achart V(n) x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    rw [mfderiv, ite_eq_left ((hq x).mdifferentiableAt (by simp)),
      ModelWithCorners.range_eq_univ, fderivWithin_univ, writtenInExtChartAt,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp]
    exact (hqChart e _ (e.val.map_source hx)).2
  refine ⟨hq, hr, hqB, ?_⟩
  intro y F
  let s : Set U := {x | q x = (euclideanModelEquiv d).symm y}
  change CompactSpace s ∧ PreconnectedSpace s
  by_cases hy : y ∈ B
  · have hs : s = (euclideanModelEquiv d ∘ q) ⁻¹' {y} := by
      ext x
      change q x = (euclideanModelEquiv d).symm y ↔ euclideanModelEquiv d (q x) = y
      constructor
      · intro h
        rw [h, (euclideanModelEquiv d).apply_symm_apply]
      · intro h
        rw [← h, (euclideanModelEquiv d).symm_apply_apply]
    have hcompact' : IsCompact s := hs ▸ hcompact {y} isCompact_singleton (singleton_subset_iff.mpr hy)
    refine ⟨isCompact_iff_compactSpace.mp hcompact', ?_⟩
    let v := (euclideanModelEquiv d).symm y
    have hv : v ∈ g.target := (hB y hy).1
    have hbase : g.symm v ∈ regularValues n d π p := (hB y hy).2.1
    have himage : Subtype.val '' s = π ⁻¹' {g.symm v} := by
      ext x
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hsrc := ((hU x.val).mp x.property).1
        change g (π x.val) = v at hx
        change π x.val = g.symm v
        rw [← hx, g.left_inv hsrc]
      · intro hx
        change π x = g.symm v at hx
        have hsrc : π x ∈ g.source := hx ▸ g.map_target hv
        have hval : g (π x) = v := by rw [hx, g.right_inv hv]
        have hmem : x ∈ U := (hU x).mpr ⟨hsrc, by
          rw [hval, show v = (euclideanModelEquiv d).symm y from rfl,
            (euclideanModelEquiv d).apply_symm_apply]
          exact hy⟩
        exact ⟨⟨x,hmem⟩,hval,rfl⟩
    apply isPreconnected_iff_preconnectedSpace.mp
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    exact himage.symm ▸ hC (g.symm v) hbase
  · have hs : s = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h : euclideanModelEquiv d (q x) ∈ B := hqB x
      change q x = (euclideanModelEquiv d).symm y at hx
      rw [hx, (euclideanModelEquiv d).apply_symm_apply] at h
      exact hy h
    exact ⟨isCompact_iff_compactSpace.mp (hs.symm ▸ isCompact_empty),
      isPreconnected_iff_preconnectedSpace.mp (hs.symm ▸ isPreconnected_empty)⟩

end LeanGeometry.Kahler
