module

public import LeanGeometry.Ilmanen1995.MergedProjection

/-! # Whole material disks in the cut

Ilmanen (1995), p. 24, last paragraph. On each merged disk meeting the cut,
the slide has the same image at all times. The endpoint restricts to a
diffeomorphism on an open subset of the original material manifold.
No injectivity of the raw map is needed.
-/

namespace LeanGeometry.Ilmanen1995

open Metric Set TopologicalSpace
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] {U : Opens M} {V : Opens N}
    (g : Diffeomorph IP IP V U ∞) (P : Opens N)

/-- The full inverse image under the endpoint, viewed as an open set of `M`. -/
@[expose] public noncomputable def materialDiskOpen : Opens M :=
  ⟨Subtype.val '' ((fun x : U ↦ (g.symm x).val) ⁻¹' (P : Set N)),
    U.isOpen.isOpenMap_subtype_val _
      (P.isOpen.preimage (continuous_subtype_val.comp g.symm.continuous))⟩

public theorem materialDiskOpen_le : materialDiskOpen g P ≤ U := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

public theorem mem_materialDiskOpen_iff (x : U) :
    x.val ∈ materialDiskOpen g P ↔ (g.symm x).val ∈ P := by
  constructor
  · rintro ⟨y, hy, he⟩
    obtain rfl : y = x := Subtype.ext he
    exact hy
  · exact fun hx ↦ ⟨x, hx, rfl⟩

/-- Smooth replacement on the original manifold, with inverse induced by `g`. -/
@[expose] public noncomputable def materialDiskDiffeomorph (hP : P ≤ V) :
    Diffeomorph IP IP (materialDiskOpen g P) P ∞ := by
  let i := Opens.inclusion (materialDiskOpen_le g P)
  let j := Opens.inclusion hP
  have hi : ContMDiff IP IP ∞ i := contMDiff_inclusion _
  have hj : ContMDiff IP IP ∞ j := contMDiff_inclusion _
  exact
    { toFun := fun x ↦ ⟨(g.symm (i x)).val, (mem_materialDiskOpen_iff g P (i x)).mp x.property⟩
      invFun := fun y ↦ ⟨(g (j y)).val, (mem_materialDiskOpen_iff g P _).mpr (by
        rw [g.symm_apply_apply]
        exact y.property)⟩
      left_inv := fun x ↦ Subtype.ext
        (congrArg (Subtype.val : U → M) (g.apply_symm_apply (i x)))
      right_inv := fun y ↦ Subtype.ext
        (congrArg (Subtype.val : V → N) (g.symm_apply_apply (j y)))
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff P _).mp
        (contMDiff_subtype_val.comp (f := g.symm ∘ i) (g.symm.contMDiff.comp hi))
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (materialDiskOpen g P) _).mp
        (contMDiff_subtype_val.comp (f := g ∘ j) (g.contMDiff.comp hj)) }

public theorem materialDiskDiffeomorph_apply (hP : P ≤ V) (x : materialDiskOpen g P) :
    (materialDiskDiffeomorph g P hP x).val =
      (g.symm ⟨x.val, materialDiskOpen_le g P x.property⟩).val := rfl

public theorem materialDiskDiffeomorph_symm_apply (hP : P ≤ V) (y : P) :
    ((materialDiskDiffeomorph g P hP).symm y).val = (g ⟨y.val, hP y.property⟩).val := rfl

/-- Restricting the domain to any cut containing the full disk does not change
the image, for an arbitrary map on the comparison neighbourhood. -/
public theorem materialDiskOpen_image_eq {B : Set M} (hB : B ⊆ U)
    (hsub : (materialDiskOpen g P : Set M) ⊆ B) {Z : Type*} (h : U → Z) :
    (fun x : B ↦ h ⟨x.val, hB x.property⟩) ''
        (Subtype.val ⁻¹' (materialDiskOpen g P : Set M)) =
      h '' ((fun x : U ↦ (g.symm x).val) ⁻¹' (P : Set N)) := by
  apply Subset.antisymm
  · rintro _ ⟨b, hb, rfl⟩
    exact ⟨⟨b.val, hB b.property⟩, (mem_materialDiskOpen_iff g P ⟨b.val, hB b.property⟩).mp hb, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hd := (mem_materialDiskOpen_iff g P u).mpr hu
    exact ⟨⟨u.val, hsub hd⟩, hd, rfl⟩

/-- One point over the closed cut forces the full disk over its open part
when the control region is preconnected and avoids the difference of the cuts.
No continuity of the material map is required. -/
public theorem whole_material_disk {E : Type*} [TopologicalSpace E]
    {X : M → E} {C O R : Set E} (hB : X ⁻¹' C ⊆ U)
    (hC : IsClosed C) (hO : IsOpen O) (hOC : O ⊆ C)
    (hR : IsPreconnected R) (havoid : Disjoint R (C \ O))
    (hFP : ∀ y : V, y.val ∈ P → X (g y).val ∈ R)
    (hmeet : ∃ x : X ⁻¹' C, (g.symm ⟨x.val, hB x.property⟩).val ∈ P) :
    (materialDiskOpen g P : Set M) ⊆ X ⁻¹' O := by
  have hmap (x : U) (hx : (g.symm x).val ∈ P) : X x.val ∈ R := by
    have hy := hFP _ hx
    rwa [g.apply_symm_apply] at hy
  have hinside : R ∩ C ⊆ O := by
    rintro z ⟨hz, hc⟩
    exact Classical.byContradiction fun hn ↦ disjoint_left.mp havoid hz ⟨hc, hn⟩
  obtain ⟨x, hx⟩ := hmeet
  have hxR := hmap ⟨x.val, hB x.property⟩ hx
  have hRO : R ⊆ O := hR.subset_of_closure_inter_subset hO
    ⟨X x.val, hxR, hinside ⟨hxR, x.property⟩⟩
    (fun _ hz ↦ hinside ⟨hz.2, closure_minimal hOC hC hz.1⟩)
  rintro _ ⟨u, hu, rfl⟩
  exact hRO (hmap u hu)

/-- The obstacle form used by the level selection in `ProjectedMaterialCut`. -/
public theorem whole_material_disk_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : M → E} {C O : Set E} {c : E} {s : ℝ} (hB : X ⁻¹' C ⊆ U)
    (hC : IsClosed C) (hO : IsOpen O) (hOC : O ⊆ C)
    (havoid : ∀ z ∈ C \ O, z ∉ closedBall c s)
    (hball : ∀ y : V, y.val ∈ P → X (g y).val ∈ ball c s)
    (hmeet : ∃ x : X ⁻¹' C, (g.symm ⟨x.val, hB x.property⟩).val ∈ P) :
    (materialDiskOpen g P : Set M) ⊆ X ⁻¹' O :=
  whole_material_disk g P hB hC hO hOC (convex_closedBall c s).isPreconnected
    (disjoint_left.mpr fun _ hz hc ↦ havoid _ hc hz)
    (fun y hy ↦ ball_subset_closedBall (hball y hy)) hmeet

namespace HasMergedProjectionDisks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {ι α : Type} [Fintype α] {V : Opens A.manifold}
    {F : A.manifold → E} {T : ι → Opens A.manifold} {s : ι → ℝ}
    {b : ι → A.manifold} {L η : ℝ} {H : unitInterval × V → A.manifold}
    {P : α → Opens A.manifold} {d : α → ℝ} {τ : ι → α}
    {X : M → E} {C O : Set E} {c : E} {r : ℝ}

/-- At every time a point has the same merged disk membership as its endpoint.
In particular no other disk contributes to the raw image of this disk. -/
public theorem mem_iff (h : HasMergedProjectionDisks A V T H P d τ η)
    (hp : IsCoveredProjection A F V T s b L H) (j : α) (t : unitInterval) (x : V) :
    H (t, x) ∈ P j ↔ x.val ∈ P j := by
  by_cases hx : ∃ i, x.val ∈ T i
  · obtain ⟨i, hi⟩ := hx
    have h₀ := h.sub i hi
    have h₁ := h.track i x hi t
    by_cases he : τ i = j
    · subst j
      exact iff_of_true h₁ h₀
    obtain ⟨_, _, hcov, _⟩ := h.cover
    have hd := disjoint_left.mp (hcov.disjoint he)
    exact iff_of_false (hd h₁) (hd h₀)
  rw [hp.fixed x (not_exists.mp hx) t]

/-- The whole preimage can be recognized from the raw projection or any
intermediate time on any subset of the comparison neighbourhood. -/
public theorem material_preimage_eq (h : HasMergedProjectionDisks A V T H P d τ η)
    (hp : IsCoveredProjection A F V T s b L H) (g : Diffeomorph IP IP V U ∞)
    (j : α) {B : Set M} (hB : B ⊆ U) (t : unitInterval) :
    (fun x : B ↦ H (t, g.symm ⟨x.val, hB x.property⟩)) ⁻¹' (P j : Set A.manifold) =
      Subtype.val ⁻¹' (materialDiskOpen g (P j) : Set M) := by
  ext x
  exact (h.mem_iff hp j t _).trans (mem_materialDiskOpen_iff g (P j) ⟨x.val, hB x.property⟩).symm

/-- A merged disk meeting the cut gives an entire material disk over the open
part. At each time of the slide the images from the closed cut, the open cut
and every intermediate restriction are the very same disk. -/
public theorem material_cut_image (h : HasMergedProjectionDisks A V T H P d τ η)
    (hp : IsCoveredProjection A F V T s b L H) (g : Diffeomorph IP IP V U ∞)
    (j : α) (hj : P j ≤ V) (hB : X ⁻¹' C ⊆ U)
    (hC : IsClosed C) (hO : IsOpen O) (hOC : O ⊆ C)
    (havoid : ∀ z ∈ C \ O, z ∉ closedBall c r)
    (hball : ∀ y : V, y.val ∈ P j → X (g y).val ∈ ball c r)
    (hmeet : ∃ x : X ⁻¹' C, (g.symm ⟨x.val, hB x.property⟩).val ∈ P j) :
    (materialDiskOpen g (P j) : Set M) ⊆ X ⁻¹' O ∧
    ∀ {B : Set M}, X ⁻¹' O ⊆ B → ∀ hBC : B ⊆ X ⁻¹' C, ∀ t,
      (fun x : B ↦ H (t, g.symm ⟨x.val, hB (hBC x.property)⟩)) ''
        (Subtype.val ⁻¹' (materialDiskOpen g (P j) : Set M)) = P j := by
  have hs := whole_material_disk_of_ball g (P j) hB hC hO hOC havoid hball hmeet
  obtain ⟨hraw, ht, _⟩ := h.material_image hp g j hj
  refine ⟨hs, ?_⟩
  intro B hOB hBC t
  exact (materialDiskOpen_image_eq g (P j) (hBC.trans hB) (hs.trans hOB)
    (fun x ↦ H (t, g.symm x))).trans ((ht t).trans hraw)

end HasMergedProjectionDisks

end LeanGeometry.Ilmanen1995
