module

public import LeanGeometry.Ilmanen1995.CoveredProjection
public import LeanGeometry.Ilmanen1995.MergedTrackDisks
import Mathlib.Tactic.Choose

/-! # Raw images on disjoint enlarged disks

Ilmanen (1995), §4, p. 24. A compact region containing the original labels
determines the admissible budget before choosing the approximation. We retain
the assignment of old disks to new ones to charge their images only once.
No disjointness of their ambient images is assumed.
-/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {ι α : Type} {V : Opens A.manifold}
    {F : A.manifold → E} {T : ι → Opens A.manifold} {s : ι → ℝ}
    {b : ι → A.manifold} {L η : ℝ} {H : unitInterval × V → A.manifold}

/-- Each old disk and its entire track lie in the same assigned disk. -/
public structure HasMergedProjectionDisks (A : EmbeddedShrinkerChartAtlas E)
    (V : Opens A.manifold) (T : ι → Opens A.manifold) (H : unitInterval × V → A.manifold)
    [Fintype α] (P : α → Opens A.manifold) (d : α → ℝ) (τ : ι → α) (η : ℝ) : Prop where
  cover : ∃ (W : Set A.manifold) (a : α → OpenPartialHomeomorph A.manifold ℂ),
    CollaredRegion.HasShortDiskCover A.immersion W P a d η ∧
    ∀ x : V, ∀ t, H (t, x) ≠ x.val → x.val ∈ W ∧ H (t, x) ∈ W
  sub : ∀ i, T i ≤ P (τ i)
  track : ∀ i, ∀ x : V, x.val ∈ T i → ∀ t, H (t, x) ∈ P (τ i)

/-- The input disks may be chosen after specifying the tolerance on the
Lipschitz-weighted sum of radii. -/
public theorem EmbeddedShrinkerChartAtlas.exists_merged_projection_tolerance
    (A : EmbeddedShrinkerChartAtlas E) {K : Set A.manifold} (hK : IsCompact K)
    (hη : 0 < η) :
    ∃ δ > 0, ∀ {V : Opens A.manifold} {F : A.manifold → E} {ι : Type} [Fintype ι]
        {T : ι → Opens A.manifold} {s : ι → ℝ} {b : ι → A.manifold} {L : ℝ}
        {H : unitInterval × V → A.manifold},
      (V : Set A.manifold) ⊆ K → (∑ i, L * s i) < δ →
      IsCoveredProjection A F V T s b L H →
      ∃ (α : Type) (_ : Fintype α) (P : α → Opens A.manifold) (d : α → ℝ) (τ : ι → α),
        HasMergedProjectionDisks A V T H P d τ η := by
  obtain ⟨δ, hδ, h⟩ := A.exists_short_disk_cover_of_connected hK hη
  refine ⟨δ, hδ, ?_⟩
  intro V F ι _ T s b L H hsub hsum hp
  obtain ⟨W, hw, hin, _⟩ := hp.exists_enlargement
  have hb (i) : b i ∈ W i := (hw i).2.2.1 (hp.anchor i)
  have hpos (i) : 0 < L * s i := by
    have hmem := (hw i).2.2.2 (hb i)
    simpa only [mem_preimage, mem_ball, dist_self] using hmem
  obtain ⟨α, _, P, a, d, hcov, hass⟩ := h ι b _ W
    (fun i ↦ hsub (hp.sub i (hp.anchor i))) hpos hsum
    (fun i ↦ ⟨(hw i).2.1, hb i, (hw i).2.2.2⟩)
  choose τ hτ using fun i ↦ (hass i).exists
  refine ⟨α, inferInstance, P, d, τ, ⟨_, a, hcov, ?_⟩,
    fun i ↦ (hw i).2.2.1.trans (hτ i), fun i x hx t ↦ hτ i (hin i x hx t)⟩
  intro x t ht
  by_cases hx : ∃ i, x.val ∈ T i
  · obtain ⟨i, hi⟩ := hx
    exact ⟨mem_iUnion.mpr ⟨i, (hw i).2.2.1 hi⟩, mem_iUnion.mpr ⟨i, hin i x hi t⟩⟩
  exact (ht (hp.fixed x (not_exists.mp hx) t)).elim

namespace HasMergedProjectionDisks

variable [Fintype α] {P : α → Opens A.manifold} {d : α → ℝ} {τ : ι → α}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}

/-- On the material preimage the endpoint diffeomorphism takes the disk
onto the whole time-zero image, with the same image at every time. -/
public theorem material_image (h : HasMergedProjectionDisks A V T H P d τ η)
    (hp : IsCoveredProjection A F V T s b L H) (g : Diffeomorph IP IP V U ∞)
    (j : α) (hj : P j ≤ V) :
    let f := fun x : U ↦ (g.symm x).val
    let B := f ⁻¹' (P j : Set A.manifold)
    let raw := (fun x : U ↦ H (0, g.symm x)) '' B
    raw = (P j : Set A.manifold) ∧
    (∀ t, (fun x : U ↦ H (t, g.symm x)) '' B = raw) ∧
    ∃ (S : Opens U) (R : Opens V) (e : Diffeomorph IP IP S R ∞),
      (S : Set U) = B ∧ (R : Set V) = Subtype.val ⁻¹' raw ∧
        ∀ x : S, (e x).val = g.symm x.val := by
  intro f B raw
  obtain ⟨W, a, hcover, hm⟩ := h.cover
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp g.symm.toHomeomorph.isEmbedding
  have hsub : (P j : Set A.manifold) ⊆ range f := by
    intro x hx
    exact ⟨g ⟨x, hj hx⟩, by simp [f]⟩
  have he (t : unitInterval) :
      (fun x : U ↦ H (t, g.symm x)) '' B = (P j : Set A.manifold) :=
    hcover.image_eq hf (H := fun z ↦ H (z.1, g.symm z.2))
      (hp.continuous.comp (continuous_fst.prodMk (g.symm.continuous.comp continuous_snd)))
      (fun x ↦ hp.one _) (fun x t ↦ hm _ t) j hsub t
  let S : Opens U := ⟨B, (P j).isOpen.preimage hf.continuous⟩
  let R : Opens V := ⟨Subtype.val ⁻¹' (P j : Set A.manifold),
    (P j).isOpen.preimage continuous_subtype_val⟩
  have hraw : raw = (P j : Set A.manifold) := he 0
  refine ⟨hraw, fun t ↦ (he t).trans hraw.symm, S, R, g.symm.subtype
    (show ∀ x : U, x ∈ S ↔ g.symm x ∈ R from fun _ ↦ Iff.rfl), rfl, ?_, ?_⟩
  · rw [hraw]
    rfl
  · intro x
    rw [Diffeomorph.subtype_apply_coe]

end HasMergedProjectionDisks

end LeanGeometry.Ilmanen1995
