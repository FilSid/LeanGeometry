module

public import LeanGeometry.Ilmanen1995.ProjectedDiskImage
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.Basic

/-! # Images of disks containing the projection tracks

Ilmanen (1995), p. 24. The original smooth comparison may move points across
a disk boundary. Here the disks are chosen *after* covering the entire tracks.
Relative to this cover, connectedness prevents travel between distinct disks,
and a fixed collar gives equality of the full open images at every time.
-/

namespace LeanGeometry.Ilmanen1995.CollaredRegion

open Function Metric Set Topology

variable {Y X ι : Type*} [TopologicalSpace Y] [TopologicalSpace X]

/-- A connected track in the union of disjoint open sets stays in the
unique member containing its endpoint. The cover need not be finite. -/
public theorem subset_patch_of_preconnected {S : ι → Set Y}
    (ho : ∀ i, IsOpen (S i)) (hd : Pairwise (Disjoint on S))
    {W : Set Y} (hw : IsPreconnected W) (hs : W ⊆ ⋃ i, S i)
    {i : ι} (hi : (W ∩ S i).Nonempty) : W ⊆ S i := by
  let U := ⋃ j ∈ ({i}ᶜ : Set ι), S j
  have hu : IsOpen U := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ ho j
  have hcover : W ⊆ S i ∪ U := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hs hx)
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    exact Or.inr (mem_iUnion₂.mpr ⟨j, h, hj⟩)
  intro x hx
  by_contra hn
  obtain ⟨y, _, hy, hy'⟩ := hw _ _ (ho i) hu hcover hi ⟨x, hx, (hcover hx).resolve_left hn⟩
  obtain ⟨j, hj, h⟩ := mem_iUnion₂.mp hy'
  exact disjoint_left.mp (hd (show j ≠ i from hj)) h hy

/-- For the parameterization of a disk, a collar fixed by the projection
makes containment sufficient for surjectivity. -/
public theorem image_eq_of_mapsTo_disk {f p : X → Y} (hf : IsEmbedding f)
    (hp : Continuous p) (e : OpenPartialHomeomorph Y ℂ) {a R : ℝ} (hR : 0 < R)
    (ht : e.target = ball 0 R) (ha : a < R) (hs : e.source ⊆ range f)
    (hm : MapsTo p (f ⁻¹' e.source) e.source)
    (hfix : ∀ x, f x ∈ e.source → a < ‖e (f x)‖ → p x = f x) :
    p '' (f ⁻¹' e.source) = e.source := by
  let D := ball (0 : ℂ) R
  have hD : D ⊆ e.target := ht.ge
  obtain ⟨x₀, _⟩ := hs (e.map_target (hD (mem_ball_self hR)))
  let _ : Nonempty X := ⟨x₀⟩
  let m := invFun f ∘ e.symm
  have he (z) (hz : z ∈ D) : f (m z) = e.symm z := invFun_eq (hs (e.map_target (hD hz)))
  have hm' : MapsTo m D (f ⁻¹' e.source) := by
    intro z hz
    change f (m z) ∈ e.source
    rw [he _ hz]
    exact e.map_target (hD hz)
  have hc : ContinuousOn m D := hf.continuousOn_iff.mpr
    ((e.continuousOn_symm.mono hD).congr (fun {z} hz ↦ he z hz))
  have hfix' (z) (hz : z ∈ D) (hz' : a < ‖z‖) : (p ∘ m) z = e.symm z := by
    exact (hfix _ (hm' hz) (by rwa [he _ hz, e.right_inv (hD hz)])).trans (he z hz)
  have him := (disk_image_eq_iff_mapsTo e ht ha (hp.comp_continuousOn hc) hfix').mpr
    (hm.comp hm')
  apply Subset.antisymm hm.image_subset
  refine him.ge.trans ?_
  rw [image_comp]
  exact image_mono hm'.image_subset

/-- Simultaneously on the selected disks. A track only has to remain in the
union when its endpoint lies in a selected disk. Other disks may be outside
the comparison domain. -/
public theorem homotopy_disk_image_eq {f : X → Y} (hf : IsEmbedding f)
    {H : unitInterval × X → Y} (hc : Continuous H) (he : ∀ x, H (1, x) = f x)
    (S : ι → Set Y) (ho : ∀ i, IsOpen (S i)) (hd : Pairwise (Disjoint on S))
    (i : ι) (e : OpenPartialHomeomorph Y ℂ) (hs : e.source = S i)
    {a R : ℝ} (hR : 0 < R) (ht : e.target = ball 0 R) (ha : a < R) (hsub : S i ⊆ range f)
    (htracks : ∀ x, f x ∈ S i → ∀ t, H (t, x) ∈ ⋃ j, S j)
    (hfix : ∀ x, f x ∈ S i → a < ‖e (f x)‖ → ∀ t, H (t, x) = f x) (t : unitInterval) :
    (fun x ↦ H (t, x)) '' (f ⁻¹' S i) = S i := by
  have hm : MapsTo (fun x ↦ H (t, x)) (f ⁻¹' S i) (S i) := by
    intro x hx
    let g (u : unitInterval) := H (u, x)
    have hg : Continuous g := hc.comp (continuous_id.prodMk continuous_const)
    have hgt : range g ⊆ ⋃ j, S j := range_subset_iff.mpr (htracks x hx)
    exact subset_patch_of_preconnected ho hd (isPreconnected_range hg) hgt
      ⟨f x, ⟨1, he x⟩, hx⟩ (mem_range_self t)
  rw [← hs] at hsub hm hfix ⊢
  exact image_eq_of_mapsTo_disk hf (hc.comp (continuous_const.prodMk continuous_id)) e
    hR ht ha hsub hm (fun x hx ha' ↦ hfix x hx ha' t)

end LeanGeometry.Ilmanen1995.CollaredRegion
