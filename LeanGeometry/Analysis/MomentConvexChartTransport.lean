module

public import LeanGeometry.Analysis.MomentConvexChart
public import Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-! # Convexity charts from local moment coordinates

The local form may contain additional orbit coordinates absent from the
formula for the map. Target affine equivalences allow a change of basis
and translation by the value at the center. All chart conclusions can be
restricted to a prescribed neighborhood before applying the local-to-global
principle, including after lifting to a covering space.
-/

public section

namespace LeanGeometry

open Filter Metric Set Topology

variable {X Y E F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Adjoining unused coordinates in an open connected set preserves
convexity charts. -/
theorem isConvexChart_comp_fst {f : X → E} {U : Set X} (hf : TauCeti.IsConvexChart f U)
    {S : Set Y} (ho : IsOpen S) (hc : IsConnected S) :
    TauCeti.IsConvexChart (f ∘ Prod.fst) (U ×ˢ S) where
  isOpen := hf.isOpen.prod ho
  convex_image := by
    rw [image_comp, fst_image_prod _ hc.nonempty]
    exact hf.convex_image
  image_mem_nhdsWithin W hW hWo p hp := by
    rw [image_comp, image_comp, fst_image_prod _ hc.nonempty]
    exact hf.image_mem_nhdsWithin _ (image_subset_iff.mpr fun _ h ↦ (hW h).1)
      (isOpenMap_fst W hWo) p.1 (mem_image_of_mem _ hp)
  isPreconnected_inter_preimage_singleton v := by
    have he : U ×ˢ S ∩ (f ∘ Prod.fst) ⁻¹' {v} = (U ∩ f ⁻¹' {v}) ×ˢ S := by
      ext p
      exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    rw [he]
    exact (hf.isPreconnected_inter_preimage_singleton v).prod hc.isPreconnected

/-- A continuous affine change of target coordinates preserves convexity
charts, including relative openness on the image. -/
theorem isConvexChart_continuousAffineEquiv_comp {f : X → E} {U : Set X}
    (hf : TauCeti.IsConvexChart f U) (a : E ≃ᴬ[ℝ] F) :
    TauCeti.IsConvexChart (a ∘ f) U where
  isOpen := hf.isOpen
  convex_image := by
    rw [image_comp]
    exact hf.convex_image.affine_image a.toAffineEquiv.toAffineMap
  image_mem_nhdsWithin W hW hWo x hx := by
    have h := a.toHomeomorph.isEmbedding.map_nhdsWithin_eq (f '' U) (f x)
    change map a (𝓝[f '' U] (f x)) = 𝓝[a '' (f '' U)] (a (f x)) at h
    rw [image_comp, image_comp, Function.comp_apply, ← h]
    exact image_mem_map (hf.image_mem_nhdsWithin W hW hWo x hx)
  isPreconnected_inter_preimage_singleton v := by
    have he : (a ∘ f) ⁻¹' {v} = f ⁻¹' {a.symm v} := Set.ext fun _ ↦ a.eq_symm_apply.symm
    rw [he]
    exact hf.isPreconnected_inter_preimage_singleton _

/-- Pull arbitrarily small convexity charts back through a local
coordinate system on which the map agrees with the model. -/
theorem exists_isConvexChart_of_openPartialHomeomorph {f : X → E} {g : Y → E}
    (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source)
    (he : f =ᶠ[𝓝 x] g ∘ e)
    (hg : ∀ W ∈ 𝓝 (e x), ∃ U ⊆ W, e x ∈ U ∧ TauCeti.IsConvexChart g U)
    (W : Set X) (hW : W ∈ 𝓝 x) :
    ∃ U ⊆ W, x ∈ U ∧ TauCeti.IsConvexChart f U := by
  let B := {z | f z = g (e z)}
  have hB : B ∈ 𝓝 x := he
  have hV := e.image_mem_nhds hx (inter_mem (e.open_source.mem_nhds hx) (inter_mem hW hB))
  rw [e.image_source_inter_eq'] at hV
  obtain ⟨U, hU, hu, hc⟩ := hg _ hV
  have ht : U ⊆ e.target := hU.trans inter_subset_left
  let V := e.symm '' U
  have hs : V ⊆ e.source := image_subset_iff.mpr fun _ h ↦ e.map_target (ht h)
  have hv : e '' V = U := e.image_symm_image_of_subset_target ht
  have hsub : V ⊆ W ∩ B := image_subset_iff.mpr (hU.trans inter_subset_right)
  have heq : EqOn f (g ∘ e) V := fun _ hz ↦ (hsub hz).2
  have hfv : f '' V = g '' U := by rw [heq.image_eq, image_comp, hv]
  refine ⟨V, hsub.trans inter_subset_left, ⟨e x, hu, e.left_inv hx⟩,
    e.isOpen_image_symm_of_subset_target hc.isOpen ht, hfv.symm ▸ hc.convex_image, ?_, ?_⟩
  · intro A hA hAo z hz
    have hAs := hA.trans hs
    rw [hfv, heq.mono hA |>.image_eq, image_comp, heq (hA hz)]
    exact hc.image_mem_nhdsWithin _ ((image_mono hA).trans hv.subset)
      (e.isOpen_image_of_subset_source hAo hAs) _ (mem_image_of_mem _ hz)
  · intro v
    have hv' : V ∩ f ⁻¹' {v} = e.symm '' (U ∩ g ⁻¹' {v}) := by
      ext z
      constructor
      · rintro ⟨hz, hz'⟩
        refine ⟨e z, ⟨hv ▸ mem_image_of_mem e hz, ?_⟩, e.left_inv (hs hz)⟩
        exact (heq hz).symm.trans hz'
      · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
        refine ⟨mem_image_of_mem _ hy, ?_⟩
        rw [mem_preimage, heq (show e.symm y ∈ V from mem_image_of_mem _ hy),
          Function.comp_apply, e.right_inv (ht hy)]
        exact hy'
    rw [hv']
    exact (hc.isPreconnected_inter_preimage_singleton v).image _
      (e.continuousOn_symm.mono (inter_subset_left.trans ht))

end LeanGeometry
