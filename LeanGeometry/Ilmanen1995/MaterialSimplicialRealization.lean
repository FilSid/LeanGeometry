module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # Realizing compatible finite simplex charts

Continuous injective charts with the face-matching and intersection
conditions of a triangulation give a homeomorphism from the realization.
The constructed homeomorphism restricts to the supplied chart on each face.
-/

namespace LeanGeometry.Ilmanen1995

open Function Set

/-- Compatible continuous embeddings of compact pieces glue to a
homeomorphism onto their union. The intersection condition specifies
which material points occur on both pieces. -/
public theorem exists_homeomorph_iUnion_of_compact_pieces
    {V M I : Type*} [TopologicalSpace V] [T2Space V] [TopologicalSpace M] [T2Space M]
    [Finite I] (s : I → Set V) (hc : ∀ i, IsCompact (s i))
    (f : ∀ i, s i → M) (hf : ∀ i, Continuous (f i)) (hi : ∀ i, Injective (f i))
    (hagrees : ∀ i j x (hx : x ∈ s i) (hy : x ∈ s j), f i ⟨x, hx⟩ = f j ⟨x, hy⟩)
    (hmeet : ∀ i j, range (f i) ∩ range (f j) = f i '' {x | x.val ∈ s j}) :
    ∃ e : (⋃ i, s i) ≃ₜ (⋃ i, range (f i)),
      ∀ i (x : s i), (e ⟨x.val, mem_iUnion.mpr ⟨i, x.property⟩⟩).val = f i x := by
  classical
  let Src := (⋃ i, s i : Set V)
  let Dst := (⋃ i, range (f i) : Set M)
  let includeSrc (i : I) (x : s i) : Src := ⟨x.val, mem_iUnion.mpr ⟨i, x.property⟩⟩
  let includeDst (i : I) (x : s i) : Dst := ⟨f i x, mem_iUnion.mpr ⟨i, mem_range_self x⟩⟩
  have hCovers : ∀ x : Src, ∃ i, x.val ∈ s i := fun x ↦ mem_iUnion.mp x.property
  choose index hindex using hCovers
  let g (x : Src) : Dst := includeDst (index x) ⟨x.val, hindex x⟩
  have hchart (i : I) (x : s i) : g (includeSrc i x) = includeDst i x :=
    Subtype.ext (hagrees (index (includeSrc i x)) i x.val _ x.property)
  have hbij : Bijective g := by
    constructor
    · intro x y hxy
      have hx : f (index x) ⟨x.val, hindex x⟩ ∈ range (f (index x)) ∩ range (f (index y)) := by
        exact ⟨mem_range_self _, ⟨⟨y.val, hindex y⟩, (congrArg Subtype.val hxy).symm⟩⟩
      rw [hmeet] at hx
      obtain ⟨z, hz, hzx⟩ := hx
      have hzx' : z.val = x.val := congrArg Subtype.val (hi _ hzx)
      have hzy : f (index y) ⟨z.val, hz⟩ = f (index y) ⟨y.val, hindex y⟩ :=
        (hagrees (index x) (index y) z.val z.property hz).symm.trans (hzx.trans (congrArg Subtype.val hxy))
      exact Subtype.ext (hzx'.symm.trans (congrArg Subtype.val (hi _ hzy)))
    · intro y
      obtain ⟨i, x, hxy⟩ := mem_iUnion.mp y.property
      exact ⟨includeSrc i x, (hchart i x).trans (Subtype.ext hxy)⟩
  have hg : Continuous g := by
    apply continuous_iff_isClosed.mpr
    intro t ht
    have heq : g ⁻¹' t = ⋃ i, includeSrc i '' ((includeDst i) ⁻¹' t) := by
      ext x
      constructor
      · intro hx
        exact mem_iUnion.mpr ⟨index x, ⟨x.val, hindex x⟩, hx, Subtype.ext rfl⟩
      · intro hx
        obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hx
        change g (includeSrc i z) ∈ t
        rwa [hchart]
    rw [heq]
    apply isClosed_iUnion_of_finite
    intro i
    let : CompactSpace (s i) := isCompact_iff_compactSpace.mp (hc i)
    have hdst : Continuous (includeDst i) := (hf i).subtype_mk _
    have hsrc : Continuous (includeSrc i) := continuous_subtype_val.subtype_mk _
    exact (((ht.preimage hdst).isCompact).image hsrc).isClosed
  let : CompactSpace Src := isCompact_iff_compactSpace.mp (isCompact_iUnion hc)
  let e : Src ≃ Dst := Equiv.ofBijective g hbij
  let eHome : Src ≃ₜ Dst := Continuous.homeoOfEquivCompactToT2 (f := e) hg
  exact ⟨eHome, fun i x ↦ congrArg Subtype.val (hchart i x)⟩

/-- A finite family of closed simplex charts covering the material carrier
gives its topological realization. The overlap and agreement hypotheses
are imposed on the actual material images of common faces. -/
public theorem exists_homeomorph_simplicialComplex_of_charts
    {V M I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M] [T2Space M]
    [Finite I] (K : Geometry.SimplicialComplex ℝ V) (t : I → Finset V)
    (ht : ∀ i, t i ∈ K.faces) (hK : K.space = ⋃ i, convexHull ℝ (t i : Set V))
    (f : ∀ i, convexHull ℝ (t i : Set V) → M)
    (hf : ∀ i, Continuous (f i)) (hi : ∀ i, Injective (f i))
    (hagrees : ∀ i j x (hx : x ∈ convexHull ℝ (t i : Set V))
        (hy : x ∈ convexHull ℝ (t j : Set V)), f i ⟨x, hx⟩ = f j ⟨x, hy⟩)
    (hmeet : ∀ i j, range (f i) ∩ range (f j) =
        f i '' {x | x.val ∈ convexHull ℝ (t i ∩ t j : Set V)})
    {P : Set M} (hP : P = ⋃ i, range (f i)) :
    ∃ e : K.space ≃ₜ P,
      ∀ i (x : convexHull ℝ (t i : Set V)),
        (e ⟨x.val, K.convexHull_subset_space (ht i) x.property⟩).val = f i x := by
  classical
  have hinter (i j : I) (x : convexHull ℝ (t i : Set V)) :
      x.val ∈ convexHull ℝ (t i ∩ t j : Set V) ↔ x.val ∈ convexHull ℝ (t j : Set V) := by
    rw [← K.convexHull_inter_convexHull (ht i) (ht j)]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨x.property, h⟩⟩
  obtain ⟨e, he⟩ :=
    exists_homeomorph_iUnion_of_compact_pieces (fun i ↦ convexHull ℝ (t i : Set V))
      (fun i ↦ (t i).finite_toSet.isCompact_convexHull ℝ) f hf hi hagrees (fun i j ↦ by
        rw [hmeet i j]
        congr
        ext x
        exact hinter i j x)
  refine ⟨((Homeomorph.setCongr hK).trans e).trans (Homeomorph.setCongr hP.symm), ?_⟩
  exact he

end LeanGeometry.Ilmanen1995
