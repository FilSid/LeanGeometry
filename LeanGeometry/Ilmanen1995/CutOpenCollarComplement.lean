module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.DenselyOrdered

/-! # Carrying connected exterior through an inward collar cut

The complement of the shifted compact region is the old exterior plus
the images of the removed collar fibers. Each fiber attaches to the old
exterior at the actual material boundary. The projection may identify
different boundary points.
-/

@[expose] public section

namespace LeanGeometry.Ilmanen1995

open Set Function Topology
open scoped unitInterval

variable {X Y B : Type*} [TopologicalSpace Y]

/-- If fibers in the complement of a trim are connected after projection
and meet the old exterior, they preserve exterior connectedness. -/
theorem isConnected_compl_image_trim_of_attached_fibers
    {U : Set Y} {V W : Set X} (p : X → Y)
    (hInj : InjOn p V) (hImage : p '' V = U) (hExterior : IsConnected Uᶜ)
    (P : B → Set X) (hW : W = ⋃ b, P b)
    (hFibers : ∀ b, IsConnected (p '' P b))
    (hAttach : ∀ b, (Uᶜ ∩ p '' P b).Nonempty)
    (hBoundary : MapsTo p Vᶜ Uᶜ) :
    IsConnected (p '' (V \ W))ᶜ := by
  have hFormula : (p '' (V \ W))ᶜ = Uᶜ ∪ ⋃ b, p '' P b := by
    apply Subset.antisymm
    · intro z hz
      by_cases hU : z ∈ U
      · obtain ⟨x,hx,rfl⟩ := hImage.symm ▸ hU
        have hWx : x ∈ W := by
          by_contra hn
          exact hz ⟨x,⟨hx,hn⟩,rfl⟩
        rw [hW] at hWx
        obtain ⟨b,hb⟩ := mem_iUnion.mp hWx
        exact Or.inr (mem_iUnion_of_mem b ⟨x,hb,rfl⟩)
      · exact Or.inl hU
    · rintro z (hU | hP) ⟨x,hx,rfl⟩
      · exact hU (hImage ▸ ⟨x,hx.1,rfl⟩)
      · obtain ⟨b,hb⟩ := mem_iUnion.mp hP
        obtain ⟨x',hx',heq⟩ := hb
        by_cases hV : x' ∈ V
        · have he := hInj hV hx.1 heq
          exact hx.2 (he ▸ (hW.symm ▸ mem_iUnion_of_mem b hx' : x' ∈ W))
        · exact (hBoundary hV) (heq ▸ (hImage ▸ ⟨x,hx.1,rfl⟩ : p x ∈ U))
  rw [hFormula]
  let Z (b : Option B) := b.elim Uᶜ (fun j ↦ Uᶜ ∪ p '' P j)
  have hUnion : Uᶜ ∪ ⋃ b, p '' P b = ⋃ b, Z b := by
    ext y
    constructor
    · rintro (hy | hy)
      · exact mem_iUnion_of_mem none hy
      obtain ⟨b,hb⟩ := mem_iUnion.mp hy
      exact mem_iUnion_of_mem (some b) (Or.inr hb)
    · intro hy
      obtain ⟨b,hb⟩ := mem_iUnion.mp hy
      cases b with
      | none => exact Or.inl hb
      | some b => exact hb.elim Or.inl (fun h ↦ Or.inr (mem_iUnion_of_mem b h))
  obtain ⟨y,hy⟩ := hExterior.nonempty
  rw [hUnion]
  refine ⟨⟨y,mem_iUnion_of_mem none hy⟩,isPreconnected_iUnion ⟨y,mem_iInter.mpr ?_⟩ ?_⟩
  · intro b
    cases b
    · exact hy
    · exact Or.inl hy
  · intro b
    cases b with
    | none => exact hExterior.isPreconnected
    | some b => exact (hExterior.union (hAttach b) (hFibers b)).isPreconnected

variable [TopologicalSpace X]

/-- Removing the low part of a true inward collar does not disconnect
the planar exterior, even when images of different zero-section points coincide. -/
theorem isConnected_compl_image_collar_trim {U : Set Y} {V : Set X}
    (p : X → Y) (hp : Continuous p) (hInj : InjOn p V) (hImage : p '' V = U)
    (hBoundary : MapsTo p Vᶜ Uᶜ) (hExterior : IsConnected Uᶜ)
    (collar : B × I → X) (hCollar : ∀ b : B, Continuous (fun t : I ↦ collar (b,t)))
    (hZero : ∀ b, collar (b,0) ∉ V) {a : I} (ha : 0 < a) :
    IsConnected (p '' (V \ collar '' ((univ : Set B) ×ˢ Iio a)))ᶜ := by
  let W := collar '' ((univ : Set B) ×ˢ Iio a)
  let P (b : B) := (fun t : I ↦ collar (b,t)) '' Iio a
  apply isConnected_compl_image_trim_of_attached_fibers p hInj hImage hExterior P
  · ext x
    change x ∈ W ↔ _
    constructor
    · rintro ⟨⟨b,t⟩,ht,rfl⟩
      exact mem_iUnion_of_mem b ⟨t,ht.2,rfl⟩
    · intro hx
      obtain ⟨b,t,ht,rfl⟩ := mem_iUnion.mp hx
      exact ⟨(b,t),⟨mem_univ b,ht⟩,rfl⟩
  · intro b
    rw [image_image]
    exact (show IsConnected (Iio a) from ⟨⟨0,ha⟩,isPreconnected_Iio⟩).image _ (hp.comp (hCollar b)).continuousOn
  · intro b
    exact ⟨p (collar (b,0)),hBoundary (hZero b),⟨_,⟨0,ha,rfl⟩,rfl⟩⟩
  · exact hBoundary

end LeanGeometry.Ilmanen1995
