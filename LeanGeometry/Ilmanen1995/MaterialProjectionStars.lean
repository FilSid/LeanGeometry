module

public import LeanGeometry.Ilmanen1995.CoveredProjection
public import LeanGeometry.Ilmanen1995.AtlasProjectionStars

/-! # Fixed projection formulas on the original material manifold

Ilmanen (1995), pp. 23–24, (24). The finite cover and formulas are specified
on one compact atlas window before the slice varies. Transfer the refined
patches to the domain of the material immersion. The transfer uses the
comparison diffeomorphism, so an intersection gives a single common label.
The patches need not be the original decomposition disks.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Metric Set TopologicalSpace
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold}
    {V : Opens A.manifold} {U : Opens M}

namespace EmbeddedShrinkerChartAtlas.ProjectionStarCover

variable (C : A.ProjectionStarCover K) (g : Diffeomorph IP IP V U ∞)

/-- The part of the original material manifold labelled by the given patch. -/
@[expose] public noncomputable def materialPatch (i : K) : Set M :=
  Subtype.val '' ((fun x : U ↦ (g.symm x).val) ⁻¹' C.patch i)

public theorem isOpen_materialPatch (i : K) : IsOpen (C.materialPatch g i) :=
  U.isOpen.isOpenMap_subtype_val _ ((C.isOpen_patch i).preimage
    (continuous_subtype_val.comp g.symm.continuous))

public theorem materialPatch_subset (i : K) : C.materialPatch g i ⊆ U := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

public theorem mem_materialPatch {x : M} (hx : x ∈ U) {i : K} :
    x ∈ C.materialPatch g i ↔ (g.symm ⟨x, hx⟩).val ∈ C.patch i := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  exact fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩

public theorem materialPatch_cover (hV : (V : Set A.manifold) ⊆ K) :
    (U : Set M) ⊆ ⋃ i ∈ C.centers, C.materialPatch g i := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (C.cover (hV (g.symm ⟨x, hx⟩).property))
  exact mem_iUnion₂.mpr ⟨i, hi, (C.mem_materialPatch g hx).mpr hxi⟩

public theorem overlap_of_materialPatch_overlap {i j : K}
    (h : (C.materialPatch g i ∩ C.materialPatch g j).Nonempty) :
    (C.patch i ∩ C.patch j).Nonempty := by
  obtain ⟨x, hi, hj⟩ := h
  have hx := C.materialPatch_subset g i hi
  exact ⟨_, (C.mem_materialPatch g hx).mp hi, (C.mem_materialPatch g hx).mp hj⟩

end EmbeddedShrinkerChartAtlas.ProjectionStarCover

/-- Compatibility of a specified comparison and its very homotopy with
the fixed selector. This records the time-zero map in atlas coordinates. -/
public structure HasMaterialProjectionStars (C : A.ProjectionStarCover K) (X : M → E)
    {V : Opens A.manifold} {U : Opens M} (g : Diffeomorph IP IP V U ∞)
    (H : unitInterval × V → A.manifold) : Prop where
  subset : (V : Set A.manifold) ⊆ K
  close : ∀ y : V, dist (X (g y).val) (A.immersion y.val) < C.radius
  zero : ∀ y : V, H (0, y) = C.project y.val (X (g y).val)

/-- Reuse the same selector, tolerance and slide as in the disk estimates. -/
public theorem ControlledSheetProjection.hasMaterialProjectionStars
    (q : ControlledSheetProjection A K) {C : A.ProjectionStarCover K}
    (hP : C.project = q.P) (hr : C.radius = q.radius) (hV : (V : Set A.manifold) ⊆ K)
    (g : Diffeomorph IP IP V U ∞) {X : M → E} {F : A.manifold → E}
    (he : ∀ y : V, F y.val = X (g y).val)
    (hc : ∀ y ∈ V, dist (F y) (A.immersion y) < q.radius) :
    HasMaterialProjectionStars C X g (fun u ↦ q.slide u.1 u.2.val (F u.2.val)) := by
  refine ⟨hV, ?_, ?_⟩
  · intro y
    rw [← he, hr]
    exact hc _ y.property
  intro y
  rw [← he, hP]
  simp [slide]

namespace HasMaterialProjectionStars

variable {C : A.ProjectionStarCover K} {g : Diffeomorph IP IP V U ∞}
    {X : M → E} {H : unitInterval × V → A.manifold}
    (h : HasMaterialProjectionStars C X g H)

include h

/-- A single formula on the entire material patch, including the portion
of any cut lying in the patch. The competitors are from its fixed sheet. -/
public theorem on_patch (i : K) {x : M} (hx : x ∈ C.materialPatch g i) :
    let y := g.symm ⟨x, C.materialPatch_subset g i hx⟩
    let z := H (0, y)
    y.val ∈ C.sheet i ∧ z = C.formula i (X x) ∧
    ContMDiffAt 𝓘(ℝ, E) IP ∞ (C.formula i) (X x) ∧ z ∈ C.sheet i ∧
    X x - A.immersion z ∈ TauCeti.normalSubspace IP A.immersion z ∧
    ∀ w ∈ C.sheet i, w ≠ z → dist (X x) (A.immersion z) < dist (X x) (A.immersion w) := by
  intro y z
  have hy := C.closure_patch_subset i
    (subset_closure ((C.mem_materialPatch g (C.materialPatch_subset g i hx)).mp hx))
  have hd := h.close y
  have he := h.zero y
  have hg : (g y).val = x := congrArg Subtype.val (g.apply_symm_apply _)
  rw [hg] at hd he
  obtain ⟨he', hs, hm, hn, hmin, _⟩ := C.on_window i y.val hy _ (mem_ball.mpr hd)
  unfold z
  rw [he]
  exact ⟨C.window_subset i hy, he', hs, hm, hn, hmin⟩

/-- Restrict to any cut, with no openness requirement on the cut itself. -/
public theorem on_cut {B : Set M} (hB : B ⊆ U) :
    let f := fun x : B ↦ g.symm ⟨x.val, hB x.property⟩
    B ⊆ ⋃ i ∈ C.centers, C.materialPatch g i ∧
    ∀ i, EqOn (fun x : B ↦ H (0, f x)) (fun x ↦ C.formula i (X x.val))
      (Subtype.val ⁻¹' C.materialPatch g i) := by
  intro f
  exact ⟨hB.trans (C.materialPatch_cover g h.subset), fun i _ hx ↦ (h.on_patch i hx).2.1⟩

/-- Once two limit patches meet, the formulas agree on the entire union
of the material patches even on slices where that pair no longer meets. -/
public theorem eqOn_union {i j : K} (hij : (C.patch i ∩ C.patch j).Nonempty) :
    EqOn (C.formula i) (C.formula j) (X '' (C.materialPatch g i ∪ C.materialPatch g j)) := by
  refine (C.eqOn_thickening_of_overlap
    (hij.mono (inter_subset_inter subset_closure subset_closure))).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  have hu := union_subset (C.materialPatch_subset g i) (C.materialPatch_subset g j) hx
  let y := g.symm ⟨x, hu⟩
  have hd := h.close y
  rw [show (g y).val = x from congrArg Subtype.val (g.apply_symm_apply _)] at hd
  refine mem_thickening_iff.mpr ⟨A.immersion y.val, mem_image_of_mem _ ?_, hd⟩
  exact hx.imp (fun h' ↦ subset_closure ((C.mem_materialPatch g hu).mp h'))
    (fun h' ↦ subset_closure ((C.mem_materialPatch g hu).mp h'))

/-- The patch formulas characterize the projection uniquely on the cut. -/
public theorem eq_of_on_cut {B : Set M} (hB : B ⊆ U) {p : B → A.manifold}
    (hp : ∀ i ∈ C.centers, EqOn p (fun x ↦ C.formula i (X x.val))
      (Subtype.val ⁻¹' C.materialPatch g i)) :
    p = fun x ↦ H (0, g.symm ⟨x.val, hB x.property⟩) := by
  obtain ⟨hcov, he⟩ := h.on_cut hB
  funext x
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hcov x.property)
  exact (hp i hi hx).trans (he i hx).symm

end HasMaterialProjectionStars

namespace EmbeddedShrinkerChartAtlas.ProjectionStarCover

variable (C : A.ProjectionStarCover K)

/-- (24) with one threshold for all pairs, even as the material manifolds,
domains and cuts vary. The hypothesis of frequent intersection may use the
whole patches, and hence applies to frequent intersections on any smaller cuts. -/
public theorem eventually_material_eqOn
    {N : ℕ → Type*} [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace (ℝ × ℝ) (N k)]
    {V : ℕ → Opens A.manifold} {U : ∀ k, Opens (N k)}
    {X : ∀ k, N k → E} {g : ∀ k, Diffeomorph IP IP (V k) (U k) ∞}
    {H : ∀ k, unitInterval × V k → A.manifold}
    (h : ∀ᶠ k in atTop, HasMaterialProjectionStars C (X k) (g k) (H k)) :
    ∀ᶠ k in atTop, ∀ i j : K,
      (∃ᶠ n in atTop, (C.materialPatch (g n) i ∩ C.materialPatch (g n) j).Nonempty) →
      EqOn (C.formula i) (C.formula j)
        (X k '' (C.materialPatch (g k) i ∪ C.materialPatch (g k) j)) := by
  filter_upwards [h] with k hk i j hij
  obtain ⟨n, hn⟩ := hij.exists
  exact hk.eqOn_union (C.overlap_of_materialPatch_overlap (g n) hn)

/-- Keep just the finitely many patches meeting the fixed core above `S`.
Each stays nonempty on every comparison covering the core. Compact separation
ensures these very indices still cover all material points above `S` in the
comparison domain, despite the displacement of their labels. -/
public theorem exists_material_core_cover (hK : IsCompact K) {S : Set E}
    (hS : IsCompact S) :
    ∃ ε > 0, ∃ t : Finset K, t ⊆ C.centers ∧
      ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
        {V : Opens A.manifold} {U : Opens M} (X : M → E) (g : Diffeomorph IP IP V U ∞),
        (V : Set A.manifold) ⊆ K → A.immersion ⁻¹' S ⊆ V →
        (∀ y : V, dist (X (g y).val) (A.immersion y.val) < ε) →
        (∀ i ∈ t, (C.materialPatch g i).Nonempty) ∧
        (U : Set M) ∩ X ⁻¹' S ⊆ ⋃ i ∈ t, C.materialPatch g i := by
  classical
  let t := C.centers.filter fun i ↦ (C.patch i ∩ A.immersion ⁻¹' S).Nonempty
  let W := ⋃ i ∈ t, C.patch i
  have ho : IsOpen W := isOpen_biUnion fun i _ ↦ C.isOpen_patch i
  have hs : S ⊆ (A.immersion '' (K \ W))ᶜ := by
    rintro _ hx ⟨y, ⟨hy, hn⟩, rfl⟩
    obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp (C.cover hy)
    exact hn (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, y, hiy, hx⟩, hiy⟩)
  obtain ⟨ε, hε, hsafe⟩ := hS.exists_cthickening_subset_open
    ((hK.diff ho).image A.continuous_immersion).isClosed.isOpen_compl hs
  refine ⟨ε, hε, t, Finset.filter_subset _ _, ?_⟩
  intro M _ _ V U X g hV hcore hd
  constructor
  · intro i hi
    obtain ⟨y, hy, hyS⟩ := (Finset.mem_filter.mp hi).2
    let z : V := ⟨y, hcore hyS⟩
    refine ⟨(g z).val, (C.mem_materialPatch g (g z).property).mpr ?_⟩
    change (g.symm (g z)).val ∈ C.patch i
    rw [g.symm_apply_apply]
    exact hy
  rintro x ⟨hx, hxS⟩
  let y := g.symm ⟨x, hx⟩
  have hdist := hd y
  rw [show (g y).val = x from congrArg Subtype.val (g.apply_symm_apply _)] at hdist
  have hw : y.val ∈ W := by
    by_contra hn
    exact hsafe (thickening_subset_cthickening _ _ (mem_thickening_iff.mpr
      ⟨X x, hxS, (dist_comm ..).trans_lt hdist⟩)) ⟨y.val, ⟨hV y.property, hn⟩, rfl⟩
  obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp hw
  exact mem_iUnion₂.mpr ⟨i, hi, (C.mem_materialPatch g hx).mpr hy⟩

end EmbeddedShrinkerChartAtlas.ProjectionStarCover

end LeanGeometry.Ilmanen1995
