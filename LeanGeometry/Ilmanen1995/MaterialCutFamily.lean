module

public import LeanGeometry.Ilmanen1995.WholeMaterialDisk
public import Mathlib.Geometry.Manifold.SmoothEmbedding

/-! # Whole material disk families on both cuts

Ilmanen (1995), p. 24. Use only the enlarged disks meeting the closed material
cut. Each of them is entirely in the open cut. The material disks are disjoint,
as are their raw images in the atlas. No disjointness after immersion in the
ambient space is required. The same family works throughout the first slide.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Manifold Metric Set TopologicalSpace
open scoped Classical ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- One specified family of material disks and raw images. Keeping the
indices explicit allows a comparison with a finer exceptional family. -/
@[expose] public def IsWholeMaterialDiskFamily (A : EmbeddedShrinkerChartAtlas E)
    (X : M → E) (C O : Set E) {V : Opens A.manifold} (f : Diffeomorph IP IP U V ∞)
    (π : unitInterval × (X ⁻¹' C) → A.manifold) (η : ℝ)
    {β : Type} [Fintype β] (D : β → Opens M) (P : β → Opens A.manifold) : Prop :=
    Pairwise (Disjoint on fun j ↦ (D j : Set M)) ∧
    Pairwise (Disjoint on fun j ↦ (P j : Set A.manifold)) ∧
    (∀ j, Bornology.IsBounded (X '' (D j : Set M)) ∧
      Bornology.IsBounded (A.immersion '' (P j : Set A.manifold))) ∧
    (∑ j, Metric.diam (X '' (D j : Set M))) < η ∧
    (∑ j, Metric.diam (A.immersion '' (P j : Set A.manifold))) < η ∧
    (∀ x : X ⁻¹' C, (∀ j, x.val ∉ D j) → ∀ t, π (t, x) = π (1, x)) ∧
    ∀ j, IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (fun y : P j ↦ A.immersion y.val) ∧
      (D j : Set M) ⊆ X ⁻¹' O ∧ Nonempty (Diffeomorph IP IP (D j) CollaredRegion.modelDisk ∞) ∧
      (∃ (hD : D j ≤ U) (hP : P j ≤ V) (e : Diffeomorph IP IP (D j) (P j) ∞),
        (∀ x : D j, (e x).val = (f ⟨x.val, hD x.property⟩).val) ∧
        ∀ y : P j, (e.symm y).val = (f.symm ⟨y.val, hP y.property⟩).val) ∧
      ∀ {B : Set M}, X ⁻¹' O ⊆ B → ∀ hBC : B ⊆ X ⁻¹' C, ∀ t,
        let p := fun x : B ↦ π (t, ⟨x.val, hBC x.property⟩)
        p ⁻¹' (P j : Set A.manifold) = Subtype.val ⁻¹' (D j : Set M) ∧
        p '' (Subtype.val ⁻¹' (D j : Set M)) = P j

/-- The actual first slide and its endpoint on the closed cut. At all times
the same open disks of the original material surface map onto the full raw
images, even after restriction to the interior. Both diameter sums are taken
in ambient space. -/
@[expose] public def HasWholeMaterialDisks (A : EmbeddedShrinkerChartAtlas E)
    (X : M → E) (C O : Set E) {V : Opens A.manifold} (f : Diffeomorph IP IP U V ∞)
    (hB : X ⁻¹' C ⊆ U) (π : unitInterval × (X ⁻¹' C) → A.manifold) (η : ℝ) : Prop :=
  (∀ x, π (1, x) = (f ⟨x.val, hB x.property⟩).val) ∧
  ∃ (β : Type) (_ : Fintype β) (D : β → Opens M) (P : β → Opens A.manifold),
    IsWholeMaterialDiskFamily A X C O f π η D P

variable {A : EmbeddedShrinkerChartAtlas E} {V : Opens A.manifold}
    {X : M → E} {C O : Set E} {η : ℝ}

namespace HasWholeMaterialDisks

variable {f : Diffeomorph IP IP U V ∞} {hB : X ⁻¹' C ⊆ U}
    {π : unitInterval × (X ⁻¹' C) → A.manifold}

/-- The same disks work for any larger diameter budget. -/
public theorem mono {κ : ℝ} (h : HasWholeMaterialDisks A X C O f hB π η) (hle : η ≤ κ) :
    HasWholeMaterialDisks A X C O f hB π κ := by
  obtain ⟨h1, β, hβ, D, P, hD, hP, hb, hX, hA, hrest⟩ := h
  exact ⟨h1, β, hβ, D, P, hD, hP, hb, hX.trans_le hle, hA.trans_le hle, hrest⟩

/-- On the boundary the first slide is stationary. -/
public theorem relative (h : HasWholeMaterialDisks A X C O f hB π η)
    (x : X ⁻¹' C) (hx : X x.val ∉ O) (t : unitInterval) : π (t, x) = π (1, x) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hoff, hd⟩ := h
  exact hoff x (fun j hj ↦ hx ((hd j).2.1 hj)) t

/-- The entire image of each intermediate cut is unchanged, including points
outside the disks. The choices `B = X ⁻¹' C` and `B = X ⁻¹' O` give both cuts. -/
public theorem range_eq (h : HasWholeMaterialDisks A X C O f hB π η)
    {B : Set M} (hOB : X ⁻¹' O ⊆ B) (hBC : B ⊆ X ⁻¹' C) (s t : unitInterval) :
    range (fun x : B ↦ π (s, ⟨x.val, hBC x.property⟩)) =
      range (fun x : B ↦ π (t, ⟨x.val, hBC x.property⟩)) := by
  obtain ⟨_, β, _, D, P, _, _, _, _, _, hoff, hd⟩ := h
  suffices hh : ∀ u v, range (fun x : B ↦ π (u, ⟨x.val, hBC x.property⟩)) ⊆
      range (fun x : B ↦ π (v, ⟨x.val, hBC x.property⟩)) from
    Subset.antisymm (hh s t) (hh t s)
  rintro u v _ ⟨x, rfl⟩
  by_cases hx : ∃ j, x.val ∈ D j
  · obtain ⟨j, hj⟩ := hx
    have him := (hd j).2.2.2.2 hOB hBC
    have hx' : π (u, ⟨x.val, hBC x.property⟩) ∈ P j := (him u).2.le ⟨x, hj, rfl⟩
    obtain ⟨y, _, hy⟩ := (him v).2.ge hx'
    exact ⟨y, hy⟩
  have he := hoff ⟨x.val, hBC x.property⟩ (not_exists.mp hx)
  exact ⟨x, (he v).trans (he u).symm⟩

end HasWholeMaterialDisks

namespace HasMergedProjectionDisks

variable {ι α : Type} [Fintype α] {F : A.manifold → E}
    {T : ι → Opens A.manifold} {s : ι → ℝ} {b : ι → A.manifold} {L : ℝ}
    {H : unitInterval × V → A.manifold} {P : α → Opens A.manifold} {d : α → ℝ} {τ : ι → α}

public theorem mono {κ : ℝ} (h : HasMergedProjectionDisks A V T H P d τ η) (hle : η ≤ κ) :
    HasMergedProjectionDisks A V T H P d τ κ := by
  obtain ⟨W, a, hc, hm⟩ := h.cover
  exact ⟨⟨W, a, { hc with total := hc.total.trans_le hle }, hm⟩, h.sub, h.track⟩

/-- Every active original disk is contained as a whole in one enlarged
disk. Several original disks may be assigned to the same enlargement. -/
@[expose] public def SubordinatesMaterialDisks (g : Diffeomorph IP IP V U ∞)
    (B : Set M) (T : ι → Opens A.manifold) {β : Type}
    (D : β → Opens M) (P : β → Opens A.manifold) : Prop :=
  ∀ i, ((materialDiskOpen g (T i) : Set M) ∩ B).Nonempty →
    ∃ j, materialDiskOpen g (T i) ≤ D j ∧ T i ≤ P j

/-- Disks that miss the closed cut may extend beyond the chart neighbourhood.
Retain precisely the active disks for the material family. -/
public theorem exists_active_material_disks (h : HasMergedProjectionDisks A V T H P d τ η)
    (hp : IsCoveredProjection A F V T s b L H) (g : Diffeomorph IP IP V U ∞)
    (he : ∀ y : V, F y.val = X (g y).val) (hB : X ⁻¹' C ⊆ U)
    (hC : IsClosed C) (hO : IsOpen O) (hOC : O ⊆ C)
    (hactive : ∀ j, (∃ y ∈ P j, y ∈ V ∧ F y ∈ C) → P j ≤ V)
    {t : Finset α} {c : α → E} {r : α → ℝ}
    (hav : ∀ z ∈ C \ O, ∀ j ∈ t, z ∉ closedBall (c j) (r j))
    (hball : ∀ j, P j ≤ V → ∀ y ∈ P j, j ∈ t ∧ F y ∈ ball (c j) (r j))
    (hr : ∀ j, 0 ≤ r j) (hsum : (∑ j, 2 * r j) < η)
    (hemb : ∀ j, P j ≤ V → IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (fun y : P j ↦ A.immersion y.val)) :
    ∃ (β : Type) (_ : Fintype β) (D : β → Opens M) (Q : β → Opens A.manifold),
      (∀ j, ((materialDiskOpen g (P j) : Set M) ∩ X ⁻¹' C).Nonempty →
        ∃ k, D k = materialDiskOpen g (P j) ∧ Q k = P j) ∧
      SubordinatesMaterialDisks (A := A) g (X ⁻¹' C) T D Q ∧
      IsWholeMaterialDiskFamily A X C O g.symm
        (fun z ↦ H (z.1, g.symm ⟨z.2.val, hB z.2.property⟩)) η D Q := by
  let a (x : X ⁻¹' C) := g.symm ⟨x.val, hB x.property⟩
  have hx (x : X ⁻¹' C) : F (a x).val ∈ C := by
    rw [he]
    unfold a
    rw [g.apply_symm_apply]
    exact x.property
  let active := fun j ↦ ∃ x, (a x).val ∈ P j
  let β := {j // active j}
  let D := fun j : β ↦ materialDiskOpen g (P j.val)
  have hP (j : β) : P j.val ≤ V := by
    obtain ⟨x, hx'⟩ := j.property
    exact hactive _ ⟨_, hx', (a x).property, hx x⟩
  have ht (j : β) : j.val ∈ t := by
    obtain ⟨x, hx'⟩ := j.property
    exact (hball _ (hP j) _ hx').1
  have hm (j : β) (y : V) (hy : y.val ∈ P j.val) : X (g y).val ∈ ball (c j.val) (r j.val) := by
    rw [← he]
    exact (hball _ (hP j) _ hy).2
  obtain ⟨_, _, hc, _⟩ := h.cover
  have hsub (j : β) : X '' (D j : Set M) ⊆ ball (c j.val) (r j.val) := by
    rintro _ ⟨_, ⟨x, hpx, rfl⟩, rfl⟩
    have hb := hm j (g.symm x) hpx
    rwa [g.apply_symm_apply] at hb
  have hdiam (j : β) : ∀ x ∈ A.immersion '' (P j.val : Set A.manifold),
      ∀ y ∈ A.immersion '' (P j.val : Set A.manifold), dist x y ≤ d j.val := by
    rintro _ ⟨x, hx', rfl⟩ _ ⟨y, hy, rfl⟩
    exact hc.diameter _ _ hx' _ hy
  refine ⟨β, inferInstance, D, fun j ↦ P j.val, ?_, ?_, ?_, ?_,
    fun j ↦ ⟨isBounded_ball.subset (hsub j), Metric.isBounded_iff.mpr ⟨_, hdiam j⟩⟩, ?_, ?_, ?_, ?_⟩
  · rintro j ⟨x, hxP, hxC⟩
    exact ⟨⟨j, ⟨x, hxC⟩, (mem_materialDiskOpen_iff g _ ⟨x, hB hxC⟩).mp hxP⟩, rfl, rfl⟩
  · rintro i ⟨x, hxT, hxC⟩
    have hx' := (mem_materialDiskOpen_iff g _ ⟨x, hB hxC⟩).mp hxT
    refine ⟨⟨τ i, ⟨x, hxC⟩, h.sub i hx'⟩, ?_, h.sub i⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, h.sub i hy, rfl⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x, hxi, rfl⟩ hj
    exact disjoint_left.mp (hc.disjoint (fun heq ↦ hij (Subtype.ext heq)))
      hxi ((mem_materialDiskOpen_iff g _ x).mp hj)
  · exact fun _ _ hij ↦ hc.disjoint (fun heq ↦ hij (Subtype.ext heq))
  · have hsum' : (∑ j : β, 2 * r j.val) < η := by
      rw [← Fintype.sum_subtype_add_sum_subtype active (fun j ↦ 2 * r j)] at hsum
      exact (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦
        mul_nonneg zero_le_two (hr j.val))).trans_lt hsum
    exact lt_of_le_of_lt (Finset.sum_le_sum fun j _ ↦
      (Metric.diam_mono (hsub j) isBounded_ball).trans (Metric.diam_ball (hr j.val))) hsum'
  · have hsum' : (∑ j : β, d j.val) < η := by
      have hd := hc.total
      rw [← Fintype.sum_subtype_add_sum_subtype active d] at hd
      exact (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ (hc.pos j.val).le)).trans_lt hd
    exact lt_of_le_of_lt (Finset.sum_le_sum fun j _ ↦
      Metric.diam_le_of_forall_dist_le (hc.pos j.val).le (hdiam j)) hsum'
  · intro x hoff u
    have hfix : ∀ i, (a x).val ∉ T i := by
      intro i hi
      have hi' := h.sub i hi
      exact hoff ⟨τ i, x, hi'⟩ ((mem_materialDiskOpen_iff g _ ⟨x.val, hB x.property⟩).mpr hi')
    exact (hp.fixed (a x) hfix u).trans (hp.one (a x)).symm
  · intro j
    obtain ⟨hs, him⟩ := h.material_cut_image hp g j.val (hP j) hB hC hO hOC
      (fun z hz ↦ hav z hz _ (ht j)) (hm j) j.property
    obtain ⟨m⟩ := hc.disk j.val
    refine ⟨hemb _ (hP j), hs, ⟨(materialDiskDiffeomorph g _ (hP j)).trans m⟩,
      ⟨materialDiskOpen_le g _, hP j, materialDiskDiffeomorph g _ (hP j),
        materialDiskDiffeomorph_apply g _ (hP j), materialDiskDiffeomorph_symm_apply g _ (hP j)⟩, ?_⟩
    intro B hOB hBC u
    exact ⟨h.material_preimage_eq hp g _ (hBC.trans hB) u, him hOB hBC u⟩

/-- Disks that miss the closed cut may extend beyond the chart neighbourhood.
Retain precisely the active disks for the material family. -/
public theorem exists_subordinate_material_disks (h : HasMergedProjectionDisks A V T H P d τ η)
    (hp : IsCoveredProjection A F V T s b L H) (g : Diffeomorph IP IP V U ∞)
    (he : ∀ y : V, F y.val = X (g y).val) (hB : X ⁻¹' C ⊆ U)
    (hC : IsClosed C) (hO : IsOpen O) (hOC : O ⊆ C)
    (hactive : ∀ j, (∃ y ∈ P j, y ∈ V ∧ F y ∈ C) → P j ≤ V)
    {t : Finset α} {c : α → E} {r : α → ℝ}
    (hav : ∀ z ∈ C \ O, ∀ j ∈ t, z ∉ closedBall (c j) (r j))
    (hball : ∀ j, P j ≤ V → ∀ y ∈ P j, j ∈ t ∧ F y ∈ ball (c j) (r j))
    (hr : ∀ j, 0 ≤ r j) (hsum : (∑ j, 2 * r j) < η)
    (hemb : ∀ j, P j ≤ V → IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (fun y : P j ↦ A.immersion y.val)) :
    ∃ (β : Type) (_ : Fintype β) (D : β → Opens M) (Q : β → Opens A.manifold),
      SubordinatesMaterialDisks (A := A) g (X ⁻¹' C) T D Q ∧
      IsWholeMaterialDiskFamily A X C O g.symm
        (fun z ↦ H (z.1, g.symm ⟨z.2.val, hB z.2.property⟩)) η D Q := by
  obtain ⟨β, hβ, D, Q, _, ht, hd⟩ := h.exists_active_material_disks hp g he hB hC hO hOC
    hactive hav hball hr hsum hemb
  exact ⟨β, hβ, D, Q, ht, hd⟩

/-- Disks that miss the closed cut may extend beyond the chart neighbourhood.
Retain precisely the active disks for the material family. -/
public theorem hasWholeMaterialDisks (h : HasMergedProjectionDisks A V T H P d τ η)
    (hp : IsCoveredProjection A F V T s b L H) (g : Diffeomorph IP IP V U ∞)
    (he : ∀ y : V, F y.val = X (g y).val) (hB : X ⁻¹' C ⊆ U)
    (hC : IsClosed C) (hO : IsOpen O) (hOC : O ⊆ C)
    (hactive : ∀ j, (∃ y ∈ P j, y ∈ V ∧ F y ∈ C) → P j ≤ V)
    {t : Finset α} {c : α → E} {r : α → ℝ}
    (hav : ∀ z ∈ C \ O, ∀ j ∈ t, z ∉ closedBall (c j) (r j))
    (hball : ∀ j, P j ≤ V → ∀ y ∈ P j, j ∈ t ∧ F y ∈ ball (c j) (r j))
    (hr : ∀ j, 0 ≤ r j) (hsum : (∑ j, 2 * r j) < η)
    (hemb : ∀ j, P j ≤ V → IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (fun y : P j ↦ A.immersion y.val)) :
    HasWholeMaterialDisks A X C O g.symm hB
      (fun z ↦ H (z.1, g.symm ⟨z.2.val, hB z.2.property⟩)) η := by
  obtain ⟨β, hβ, D, Q, _, hd⟩ := h.exists_subordinate_material_disks hp g he hB hC hO hOC
    hactive hav hball hr hsum hemb
  exact ⟨fun x ↦ hp.one _, β, hβ, D, Q, hd⟩

end HasMergedProjectionDisks

end LeanGeometry.Ilmanen1995
