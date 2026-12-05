module

public import LeanGeometry.Ilmanen1995.CutOpenInwardProjection

/-! # Exact frontier after faithfully composing local inward pushes -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology

/-- Properties of a local push needed to read the actual frontier after
a finite composition. A rim point entering the interior has a witness
of nearby removed interior points. -/
public structure InwardPushStep {X : Type*} [TopologicalSpace X] (V : Set X) where
  push : X → X
  continuous_push : Continuous push
  injective_push : Injective push
  maps_interior : MapsTo push V V
  open_image_of_subset : ∀ W : Set X, IsOpen W → W ⊆ V → IsOpen (push '' W)
  approaches_removed : ∀ x ∉ V, push x ∈ V → push x ∈ closure (V \ range push)

namespace InwardPushStep

variable {X : Type*} [TopologicalSpace X] {V : Set X}

/-- An open map on the interior subtype supplies the open-image field
of a local inward push. -/
public theorem isOpen_image_of_isOpenMap_domRestrict
    {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    (hf : IsOpenMap (fun x : V ↦ f x.val)) {W : Set X} (hW : IsOpen W) (hWV : W ⊆ V) :
    IsOpen (f '' W) := by
  have he : (fun x : V ↦ f x.val) '' ((↑) ⁻¹' W : Set V) = f '' W := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hWV hx⟩,hx,rfl⟩
  rw [← he]
  exact hf _ (hW.preimage continuous_subtype_val)

/-- The identity makes no rim point enter the interior. -/
@[expose] public def id (V : Set X) : InwardPushStep V where
  push := _root_.id
  continuous_push := continuous_id
  injective_push := injective_id
  maps_interior := mapsTo_id V
  open_image_of_subset W hW _ := by simpa only [image_id] using hW
  approaches_removed x hx h := (hx h).elim

/-- The exterior witness persists through later pushes. At a point
moved inward for the first time it comes from that push's own omitted
material points. -/
@[expose] public def comp (g f : InwardPushStep V) : InwardPushStep V where
  push := g.push ∘ f.push
  continuous_push := g.continuous_push.comp f.continuous_push
  injective_push := g.injective_push.comp f.injective_push
  maps_interior := g.maps_interior.comp f.maps_interior
  open_image_of_subset W hW hWV :=
    image_comp g.push f.push W ▸ g.open_image_of_subset _ (f.open_image_of_subset _ hW hWV)
      ((image_mono hWV).trans (mapsTo_iff_image_subset.mp f.maps_interior))
  approaches_removed x hx hg := by
    by_cases hi : f.push x ∈ V
    · have hloc := f.approaches_removed x hx hi
      have hImage : g.push '' (V \ range f.push) ⊆ V \ range (g.push ∘ f.push) := by
        rintro _ ⟨z,hz,rfl⟩
        refine ⟨g.maps_interior hz.1,?_⟩
        rintro ⟨w,hw⟩
        exact hz.2 ⟨w,g.injective_push hw⟩
      exact closure_mono hImage (mem_closure_image g.continuous_push.continuousAt hloc)
    · refine closure_mono ?_ (g.approaches_removed (f.push x) hi hg)
      rintro y ⟨hy,hg⟩
      exact ⟨hy,fun ⟨z,hz⟩ ↦ hg ⟨f.push z,hz⟩⟩

/-- Once every genuine rim point has been moved inward, the projected
compact image has exactly the literal pushed boundary as its frontier.
The proof uses openness of the true interiors and the omitted points
supplied by the local pushes. -/
public theorem projected_frontier
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace X]
    (s : InwardPushStep V) (hV : IsOpen V) (hDense : Dense V)
    {p : X → Y} (hp : Continuous p) (hpI : InjOn p V)
    (hpOpen : ∀ W : Set X, IsOpen W → W ⊆ V → IsOpen (p '' W))
    (hInto : range s.push ⊆ V) :
    let q := p ∘ s.push
    let K := range q
    IsCompact K ∧ K = closure (interior K) ∧
      q '' V = interior K ∧ frontier K = q '' Vᶜ := by
  intro q K
  have hq := isClosedEmbedding_project_after_inward hp hpI s.continuous_push s.injective_push hInto
  have hK : IsCompact K := isCompact_range hq.continuous
  have hImage : IsOpen (q '' V) := by
    change IsOpen ((p ∘ s.push) '' V)
    rw [image_comp]
    exact hpOpen _ (s.open_image_of_subset V hV Subset.rfl) (mapsTo_iff_image_subset.mp s.maps_interior)
  have hInterior : q '' V ⊆ interior K := hImage.subset_interior_iff.mpr (image_subset_range _ _)
  have hRim : q '' Vᶜ ⊆ frontier K := by
    rintro _ ⟨x,hx,rfl⟩
    have hOld := s.approaches_removed x hx (hInto (mem_range_self x))
    have hOutside : p '' (V \ range s.push) ⊆ Kᶜ := by
      rintro _ ⟨y,hy,rfl⟩ ⟨z,hz⟩
      have he := hpI (hInto (mem_range_self z)) hy.1 hz
      exact hy.2 ⟨z,he⟩
    have hExt := closure_mono hOutside (mem_closure_image hp.continuousAt hOld)
    rw [closure_compl] at hExt
    exact ⟨subset_closure (mem_range_self x),hExt⟩
  have hFront : frontier K ⊆ q '' Vᶜ := by
    intro y hy
    have hyK : y ∈ K := hK.isClosed.closure_eq ▸ hy.1
    obtain ⟨x,rfl⟩ := hyK
    exact ⟨x,fun hx ↦ hy.2 (hInterior (mem_image_of_mem q hx)),rfl⟩
  have hExact : q '' V = interior K := by
    refine hInterior.antisymm ?_
    intro y hy
    obtain ⟨x,rfl⟩ := interior_subset hy
    exact ⟨x,by
      by_contra hx
      exact (hRim (mem_image_of_mem q hx)).2 hy,rfl⟩
  have hClos : K ⊆ closure (interior K) := by
    rintro _ ⟨x,rfl⟩
    rw [← hExact]
    exact mem_closure_image hq.continuous.continuousAt (hDense x)
  exact ⟨hK,hClos.antisymm (closure_minimal interior_subset hK.isClosed),hExact,hFront.antisymm hRim⟩

end InwardPushStep

end LeanGeometry.Ilmanen1995
