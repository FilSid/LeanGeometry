module

public import LeanGeometry.Ilmanen1995.PrescribedDiskAssignment
public import LeanGeometry.Ilmanen1995.EmbeddedStarDisks
import Mathlib.Tactic.NormNum

/-! # A single projection formula for each whole replacement disk

Ilmanen (1995), p. 24, (24). Use a single fixed label on the entire
enlargement, even if it receives several prescribed exceptions. The
image equality concerns the actual raw projection of the enlargement.
-/

namespace LeanGeometry.Ilmanen1995.IsLabeledDiskComparison

open Function Metric Set TopologicalSpace
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold}

private theorem connected_model : IsConnected (CollaredRegion.modelDisk : Set (ℝ × ℝ)) := by
  let e := Complex.equivRealProdCLM.symm
  have he : (CollaredRegion.modelDisk : Set (ℝ × ℝ)) = e ⁻¹' ball (0 : ℂ) (9 / 4) := by
    ext x
    rw [mem_preimage, mem_ball, dist_zero_right]
    rfl
  rw [he]
  exact (isConnected_ball (by norm_num)).preimage_of_isOpenMap e.injective
    e.toHomeomorph.isOpenMap (fun y _ ↦ e.surjective y)

/-- A priori radius, fixed before the varying material sets and the cut.
Each enlargement has a single formula which works throughout the disk.
This includes the sets where the raw projection may fail to be injective. -/
public theorem exists_disk_formula_radius (S : A.ProjectionStarCover K) (hK : IsCompact K) :
    ∃ δ > 0, ∀ {η : ℝ} {U : Opens M} {V : Opens A.manifold} {J ι β : Type}
      {X : M → E} {C O : Set E} {g : Diffeomorph IP IP V U ∞} {hB : X ⁻¹' C ⊆ U}
      {π : unitInterval × (X ⁻¹' C) → A.manifold} {W : J → Set A.manifold} {L : J → Set M}
      [Fintype ι] {T : ι → Opens A.manifold} [Fintype β] {D : β → Opens M}
      {P : β → Opens A.manifold}, η ≤ δ → O ⊆ C →
      IsLabeledDiskComparison S X C O g hB π η W L T D P →
      ∀ j, ∃ i ∈ S.centers, closure (P j : Set A.manifold) ⊆ S.patch i ∧
        (D j : Set M) ⊆ S.materialPatch g i ∧ S.formula i '' (X '' (D j : Set M)) = P j ∧
        ∀ x : X ⁻¹' C, x.val ∈ D j → π (0, x) = S.formula i (X x.val) := by
  obtain ⟨δ, hδ, hs⟩ := S.exists_embedded_disk_radius hK
  refine ⟨δ, hδ, ?_⟩
  intro η U V J ι β X C O g hB π W L _ T _ D P hη hOC hc j
  obtain ⟨_, _, hb, _, hsum, _, hd⟩ := hc.disks
  obtain ⟨_, hsub, ⟨u⟩, ⟨hD, hP, e, he, _⟩, hraw⟩ := hd j
  obtain ⟨H, hH, hπ⟩ := hc.stars
  have hconn : IsConnected (P j : Set A.manifold) := by
    let : ConnectedSpace CollaredRegion.modelDisk := isConnected_iff_connectedSpace.mp connected_model
    let f := u.symm.trans e
    have hr : range (fun x ↦ (f x).val) = (P j : Set A.manifold) := by
      rw [show (fun x ↦ (f x).val) = Subtype.val ∘ f from rfl, range_comp,
        show range f = univ from f.surjective.range_eq, image_univ, Subtype.range_coe]
    rw [← hr]
    exact isConnected_range (continuous_subtype_val.comp f.continuous)
  have hsmall := (Finset.single_le_sum
    (f := fun k ↦ Metric.diam (A.immersion '' (P k : Set A.manifold)))
    (fun _ _ ↦ Metric.diam_nonneg) (Finset.mem_univ j)).trans_lt (hsum.trans_le hη)
  obtain ⟨y, hy⟩ := hconn.nonempty
  obtain ⟨i, hi, hiP, _⟩ := hs (P j) hconn.isPreconnected ⟨y, hy, hH.subset (hP hy)⟩
    (fun x hx z hz ↦ (dist_le_diam_of_mem (hb j).2
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hz)).trans_lt hsmall)
  have hiD : (D j : Set M) ⊆ S.materialPatch g i := by
    intro x hx
    apply (S.mem_materialPatch g (hD hx)).mpr
    rw [← he ⟨x, hx⟩]
    exact hiP (subset_closure (e ⟨x, hx⟩).property)
  have heq (x : X ⁻¹' C) (hx : x.val ∈ D j) : π (0, x) = S.formula i (X x.val) := by
    rw [hπ]
    exact (hH.on_patch i (hiD hx)).2.1
  refine ⟨i, hi, hiP, hiD, ?_, heq⟩
  have hr := (hraw (preimage_mono hOC) Subset.rfl 0).2
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hr.le ⟨⟨x, hOC (hsub hx)⟩, hx, heq _ hx⟩
  intro z hz
  obtain ⟨x, hx, he'⟩ := hr.ge hz
  exact ⟨_, mem_image_of_mem _ (show x.val ∈ D j from hx), (heq x hx).symm.trans he'⟩

end LeanGeometry.Ilmanen1995.IsLabeledDiskComparison
