module

public import LeanGeometry.Ilmanen1995.CoveredProjection
public import LeanGeometry.Ilmanen1995.AtlasProjectionStars

/-! # Fixed stars for the controlled projection slide

Ilmanen (1995), p. 24, (24). In the coordinates of a filled comparison the
label is the point itself. Restrict one fixed family of stars to each open
comparison domain; do not rechoose the projection or shrink its radius.
-/

namespace LeanGeometry.Ilmanen1995.ControlledSheetProjection

open Metric Set TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold} (q : ControlledSheetProjection A K)

/-- Turn the local data of the specified selector into a finite star cover. -/
public theorem exists_projectionStarCover (hK : IsCompact K) :
    ∃ C : A.ProjectionStarCover K, C.project = q.P ∧ C.radius = q.radius := by
  classical
  choose! V U p ho hx hs hu hp using q.patch
  let W (x : A.manifold) := if x ∈ K then V x else ∅
  let f (x : A.manifold) := if h : x ∈ K then p x h else fun _ : E ↦ x
  have hw (x) : IsOpen (W x) := by
    by_cases h : x ∈ K
    · simpa only [W, h, ↓reduceIte] using ho x h
    · simp [W, h]
  obtain ⟨s, hc⟩ := hK.elim_finite_subcover W hw (fun x h ↦
    mem_iUnion.mpr ⟨x, by simpa only [W, h, ↓reduceIte] using hx x h⟩)
  apply A.exists_projectionStarCover_of_uniform hK q.pos q.P (s.filter (· ∈ K)) V U f
  · intro y hy
    obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.mp (hc hy)
    by_cases h : x ∈ K
    · exact mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr ⟨hxs, h⟩,
        by simpa only [W, h, ↓reduceIte] using hyx⟩
    · simp [W, h] at hyx
  · intro x h
    have hk := (Finset.mem_filter.mp h).2
    refine ⟨ho x hk, hs x hk, hu x hk, ?_⟩
    simpa only [f, hk, ↓reduceDIte] using hp x hk

/-- One fixed finite cover works for every comparison on this compact window.
The restricted patches cover the comparison domain. On their union for any
intersecting pair, the two ambient formulas agree, not just on the overlap. -/
public theorem exists_materialStars (hK : IsCompact K) :
    ∃ C : A.ProjectionStarCover K, C.project = q.P ∧ C.radius = q.radius ∧
      ∀ (V : Opens A.manifold) (F : A.manifold → E), (V : Set A.manifold) ⊆ K →
        (∀ y ∈ V, dist (F y) (A.immersion y) < q.radius) →
        let H := fun u : unitInterval × A.manifold ↦ q.slide u.1 u.2 (F u.2)
        let D := fun i ↦ C.patch i ∩ (V : Set A.manifold)
        (V : Set A.manifold) ⊆ ⋃ i ∈ C.centers, D i ∧
        (∀ i, EqOn (fun y ↦ H (0, y)) (C.formula i ∘ F) (D i)) ∧
        ∀ i j, (D i ∩ D j).Nonempty → EqOn (C.formula i) (C.formula j) (F '' (D i ∪ D j)) := by
  obtain ⟨C, hP, hr⟩ := q.exists_projectionStarCover hK
  refine ⟨C, hP, hr, ?_⟩
  intro V F hV hF H D
  have hd (y) (hy : y ∈ V) : dist (F y) (A.immersion y) < C.radius := hr.symm ▸ hF y hy
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (C.cover (hV hy))
    exact mem_iUnion₂.mpr ⟨i, hi, hyi, hy⟩
  · intro i y hy
    have he := (C.on_window i y (C.closure_patch_subset i (subset_closure hy.1))
      (F y) (mem_ball.mpr (hd y hy.2))).1
    rw [hP] at he
    simpa [H, slide] using he
  · intro i j hij
    exact C.eqOn_of_material_overlap (f := id) (fun _ hy ↦ hy.1) (fun _ hy ↦ hy.1) hij
      (fun y hy ↦ hd y (hy.elim And.right And.right))

end LeanGeometry.Ilmanen1995.ControlledSheetProjection
