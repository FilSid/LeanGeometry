module

public import LeanGeometry.Ilmanen1995.MaterialProjectionStars
public import LeanGeometry.Ilmanen1995.MergedProjection
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-! # Small connected disks stay inside a single labelled patch

Ilmanen (1995), p. 24, (24) and the enlarged replacement disks. Separate a
compact core from its surrounding annulus on the same embedded sheet. This
gives a uniform extrinsic radius for connected sets anchored on a compact
part of the parameter surface. No separation from other sheets is assumed.
-/

namespace LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas.ProjectionStarCover

open Filter Function Manifold Metric Set TopologicalSpace Topology
open scoped ContDiff
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold} (C : A.ProjectionStarCover K)

private theorem exists_patch_buffer {x : A.manifold} {i : K} (hx : x ∈ C.patch i) :
    ∃ (V : Set A.manifold) (r : ℝ), IsOpen V ∧ x ∈ V ∧ 0 < r ∧ ∀ y ∈ V,
      ∀ W : Set A.manifold, IsPreconnected W → y ∈ W →
      W ⊆ A.immersion ⁻¹' ball (A.immersion y) r → closure W ⊆ C.patch i := by
  let : LocallyCompactSpace A.manifold := ChartedSpace.locallyCompactSpace (ℝ × ℝ) A.manifold
  obtain ⟨L, hL, hxL, hLi⟩ := exists_compact_subset (C.isOpen_patch i) hx
  obtain ⟨B, hB, hLB, hBi⟩ := exists_compact_between hL (C.isOpen_patch i) hLi
  have hBW : B ⊆ C.window i := hBi.trans (subset_closure.trans (C.closure_patch_subset i))
  have hsep : A.immersion '' L ⊆ (A.immersion '' (B \ interior B))ᶜ := by
    rintro _ ⟨a, ha, rfl⟩ ⟨b, ⟨hb, hn⟩, he⟩
    have hab : b = a := by
      rw [← C.formula_immersion (hBW hb), he,
        C.formula_immersion (hBW (interior_subset (hLB ha)))]
    exact hn (hab.symm ▸ hLB ha)
  obtain ⟨r, hr, hd⟩ := (hL.image A.continuous_immersion).exists_thickening_subset_open
    ((hB.diff isOpen_interior).image A.continuous_immersion).isClosed.isOpen_compl hsep
  refine ⟨interior L, r, isOpen_interior, hxL, hr, ?_⟩
  intro y hy W hW hyW hsub
  have hcov : W ⊆ interior B ∪ Bᶜ := by
    intro z hz
    by_cases h : z ∈ B
    · left
      by_contra hn
      exact hd (mem_thickening_iff.mpr ⟨_, mem_image_of_mem _ (interior_subset hy),
        mem_ball.mp (hsub hz)⟩) ⟨z, ⟨h, hn⟩, rfl⟩
    exact Or.inr h
  refine (closure_minimal ?_ hB.isClosed).trans hBi
  intro z hz
  by_contra hn
  obtain ⟨w, _, hw, hn'⟩ := hW _ _ isOpen_interior hB.isClosed.isOpen_compl hcov
    ⟨y, hyW, hLB (interior_subset hy)⟩ ⟨z, hz, hn⟩
  exact hn' (interior_subset hw)

/-- The patch may be fixed at the anchor before choosing the connected
set. Only the anchor needs to belong to the compact window. -/
public theorem exists_connected_patch_radius (hK : IsCompact K) :
    ∃ δ > 0, ∀ x ∈ K, ∃ i ∈ C.centers, ∀ W : Set A.manifold, IsPreconnected W → x ∈ W →
      W ⊆ A.immersion ⁻¹' ball (A.immersion x) δ → closure W ⊆ C.patch i := by
  choose i hi hx using fun x : K ↦ mem_iUnion₂.mp (C.cover x.property)
  choose V r ho hv hr hsub using fun x : K ↦ C.exists_patch_buffer (hx x)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V ho
    (fun x h ↦ mem_iUnion.mpr ⟨⟨x, h⟩, hv ⟨x, h⟩⟩)
  have hsmall : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ a ∈ s, b < r a := s.eventually_all.mpr fun a _ ↦
    (eventually_lt_nhds (hr a)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hd⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin).and
    hsmall).exists
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨i a, hi a, fun W hW hxW hw ↦ hsub a x hxa W hW hxW
    (hw.trans (preimage_mono (ball_subset_ball (hd a ha).le)))⟩

/-- In a single window the atlas immersion restricts to a smooth embedding. -/
public theorem isSmoothEmbedding_of_subset_window {i : K} (P : Opens A.manifold)
    (hP : (P : Set A.manifold) ⊆ C.window i) :
    IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (fun x : P ↦ A.immersion x.val) := by
  have he : IsSmoothEmbedding IP IP ∞ (Subtype.val : P → A.manifold) := .of_opens P
  refine ⟨?_, (C.isEmbedding_window i).comp (IsEmbedding.inclusion hP)⟩
  refine (A.contMDiff_immersion.comp he.contMDiff).isImmersion_of_injective_mfderiv
    (by simp) fun x ↦ ?_
  rw [mfderiv_comp x (A.contMDiff_immersion.mdifferentiable (by simp) _)
    (he.contMDiff.mdifferentiable (by simp) _), ContinuousLinearMap.coe_comp]
  exact (A.injective_mfderiv_immersion _).comp (he.isImmersion.mfderiv_injective (by simp) x)

/-- A single smallness bound puts each connected open disk, including its
closure, inside one of the finitely many patches. -/
public theorem exists_embedded_disk_radius (hK : IsCompact K) :
    ∃ δ > 0, ∀ P : Opens A.manifold, IsPreconnected (P : Set A.manifold) →
      ((P : Set A.manifold) ∩ K).Nonempty →
      (∀ y ∈ P, ∀ z ∈ P, dist (A.immersion y) (A.immersion z) < δ) →
      ∃ i ∈ C.centers, closure (P : Set A.manifold) ⊆ C.patch i ∧
        IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (fun x : P ↦ A.immersion x.val) := by
  obtain ⟨δ, hδ, h⟩ := C.exists_connected_patch_radius hK
  refine ⟨δ, hδ, ?_⟩
  rintro P hp ⟨x, hx, hxK⟩ hd
  obtain ⟨i, hi, hsub⟩ := h x hxK
  have he := hsub _ hp hx (fun y hy ↦ mem_ball.mpr (hd y hy x hx))
  exact ⟨i, hi, he, C.isSmoothEmbedding_of_subset_window P
    (subset_closure.trans (he.trans (subset_closure.trans (C.closure_patch_subset i))))⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold IP ∞ M]
    {V : Opens A.manifold} {U : Opens M}

private theorem isSmoothEmbedding_precomp {P : Opens A.manifold} {D : Opens M}
    (e : Diffeomorph IP IP D P ∞)
    (h : IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (fun x : P ↦ A.immersion x.val)) :
    IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (fun x : D ↦ A.immersion (e x).val) := by
  refine ⟨?_, h.isEmbedding.comp e.toHomeomorph.isEmbedding⟩
  refine (h.contMDiff.comp e.contMDiff).isImmersion_of_injective_mfderiv (by simp) fun x ↦ ?_
  rw [mfderiv_comp x (h.contMDiff.mdifferentiable (by simp) _)
    (e.mdifferentiable (by simp) _), ContinuousLinearMap.coe_comp,
    ← e.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (h.isImmersion.mfderiv_injective (by simp) _).comp
    (e.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- Pull a parameter disk back to the original manifold. The restriction
of the comparison inverse, followed by the atlas immersion, embeds it
smoothly. This makes no assertion about the original material immersion. -/
public theorem exists_material_embedded_disk {i : K} (g : Diffeomorph IP IP V U ∞)
    {P : Opens A.manifold} (hP : P ≤ V) (hi : (P : Set A.manifold) ⊆ C.patch i) :
    ∃ (D : Opens M) (hD : D ≤ U) (e : Diffeomorph IP IP D P ∞),
      (D : Set M) = Subtype.val '' ((fun x : U ↦ (g.symm x).val) ⁻¹' (P : Set A.manifold)) ∧
      (D : Set M) ⊆ C.materialPatch g i ∧
      (∀ x : D, (e x).val = (g.symm ⟨x.val, hD x.property⟩).val) ∧
      IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (fun x : D ↦ A.immersion (e x).val) ∧
      range (fun x : D ↦ A.immersion (e x).val) = A.immersion '' (P : Set A.manifold) := by
  let B := (fun x : U ↦ (g.symm x).val) ⁻¹' (P : Set A.manifold)
  let D : Opens M := ⟨Subtype.val '' B, U.isOpen.isOpenMap_subtype_val _
    (P.isOpen.preimage (continuous_subtype_val.comp g.symm.continuous))⟩
  have hD : D ≤ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  let f : D → U := fun x ↦ ⟨x.val, hD x.property⟩
  let k : P → V := fun y ↦ ⟨y.val, hP y.property⟩
  have hf : ContMDiff IP IP ∞ f :=
    (ContMDiff.subtypeVal_comp_iff U f).mp contMDiff_subtype_val
  have hk : ContMDiff IP IP ∞ k :=
    (ContMDiff.subtypeVal_comp_iff V k).mp contMDiff_subtype_val
  have hm (x : D) : (g.symm (f x)).val ∈ P := by
    rcases x with ⟨_, y, hy, rfl⟩
    exact hy
  have h1 := contMDiff_subtype_val.comp (g.symm.contMDiff.comp hf)
  have h2 := contMDiff_subtype_val.comp (g.contMDiff.comp hk)
  let e : Diffeomorph IP IP D P ∞ :=
    { toFun := fun x ↦ ⟨(g.symm (f x)).val, hm x⟩
      invFun := fun y ↦ ⟨(g (k y)).val, g (k y), by
        change (g.symm (g (k y))).val ∈ P
        rw [g.symm_apply_apply]
        exact y.property, rfl⟩
      left_inv := fun x ↦ Subtype.ext
        (congrArg (Subtype.val : U → M) (g.apply_symm_apply (f x)))
      right_inv := fun y ↦ Subtype.ext
        (congrArg (Subtype.val : V → A.manifold) (g.symm_apply_apply (k y)))
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff P _).mp h1
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff D _).mp h2 }
  refine ⟨D, hD, e, rfl, image_mono (preimage_mono hi), fun _ ↦ rfl,
    isSmoothEmbedding_precomp e (C.isSmoothEmbedding_of_subset_window P
      (hi.trans (subset_closure.trans (C.closure_patch_subset i)))), ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact mem_image_of_mem _ (e x).property
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨e.symm ⟨y, hy⟩, by simp only [e.apply_symm_apply]⟩

/-- On each merged disk lying inside the comparison, one of the fixed
ambient projection formulas has image exactly the parameter disk. The
replacement is a smooth embedding of the original material disk onto the
immersed image of that same parameter disk. -/
public theorem exists_merged_embedding_radius (hK : IsCompact K) :
    ∃ δ > 0, ∀ {η : ℝ} {V : Opens A.manifold} {U : Opens M}
      {X : M → E} {F : A.manifold → E} {g : Diffeomorph IP IP V U ∞}
      {H : unitInterval × V → A.manifold} {ι α : Type} [Fintype α]
      {T : ι → Opens A.manifold} {s : ι → ℝ} {b : ι → A.manifold} {L : ℝ}
      {P : α → Opens A.manifold} {d : α → ℝ} {τ : ι → α},
      η ≤ δ → HasMaterialProjectionStars C X g H → IsCoveredProjection A F V T s b L H →
      HasMergedProjectionDisks A V T H P d τ η → ∀ j, P j ≤ V →
      ∃ i ∈ C.centers, closure (P j : Set A.manifold) ⊆ C.patch i ∧
        IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (fun y : P j ↦ A.immersion y.val) ∧
        ∃ (D : Opens M) (hD : D ≤ U) (e : Diffeomorph IP IP D (P j) ∞),
          Nonempty (Diffeomorph IP IP D CollaredRegion.modelDisk ∞) ∧
          (D : Set M) = Subtype.val '' ((fun x : U ↦ (g.symm x).val) ⁻¹' (P j : Set A.manifold)) ∧
          (D : Set M) ⊆ C.materialPatch g i ∧
          (∀ x : D, (e x).val = (g.symm ⟨x.val, hD x.property⟩).val) ∧
          C.formula i '' (X '' (D : Set M)) = (P j : Set A.manifold) ∧
          IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (fun x : D ↦ A.immersion (e x).val) ∧
          range (fun x : D ↦ A.immersion (e x).val) = A.immersion '' (P j : Set A.manifold) := by
  obtain ⟨δ, hδ, hs⟩ := C.exists_embedded_disk_radius hK
  refine ⟨δ, hδ, ?_⟩
  intro η V U X F g H ι α _ T s b L P d τ hη hstars hp hm j hj
  obtain ⟨W, a, hc, _⟩ := hm.cover
  have hconn : IsConnected (P j : Set A.manifold) := by
    rw [← hc.source, ← (a j).symm_image_target_eq_source]
    apply IsConnected.image _ _ (a j).continuousOn_symm
    rw [hc.target]
    exact isConnected_ball (by norm_num)
  have hsmall : d j < δ := lt_of_le_of_lt
    (Finset.single_le_sum (f := d) (fun i _ ↦ (hc.pos i).le) (Finset.mem_univ j))
    (hc.total.trans_le hη)
  obtain ⟨y, hy⟩ := hconn.nonempty
  obtain ⟨i, hi, hsub, he⟩ := hs (P j) hconn.isPreconnected ⟨y, hy, hstars.subset (hj hy)⟩
    (fun u hu v hv ↦ (hc.diameter j u hu v hv).trans_lt hsmall)
  obtain ⟨D, hD, e, heq, hd, he', hemb, hr⟩ :=
    C.exists_material_embedded_disk g hj (subset_closure.trans hsub)
  refine ⟨i, hi, hsub, he, D, hD, e, ⟨e.trans (hc.disk j).some⟩,
    heq, hd, he', ?_, hemb, hr⟩
  refine Eq.trans ?_ (hm.material_image hp g j hj).1
  rw [heq, image_image, image_image]
  apply image_congr
  intro x hx
  exact (hstars.on_patch i (hd (heq.symm ▸ mem_image_of_mem _ hx))).2.1.symm

end LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas.ProjectionStarCover
