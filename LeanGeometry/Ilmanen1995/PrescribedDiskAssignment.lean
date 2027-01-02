module

public import LeanGeometry.Ilmanen1995.PrescribedMaterialDisks

/-! # The prescribed pieces and their actual projection images

Each connected exception used in the construction belongs to a unique
enlargement. All its tracks remain inside that disk's raw image, which
the endpoint parameterizes diffeomorphically using the full enlarged disk.
-/

namespace LeanGeometry.Ilmanen1995.HasPrescribedWholeProjectionOn

open Function Metric Set TopologicalSpace
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold}
    {U : Opens M} {V : Opens A.manifold} {J γ : Type}
    {S : A.ProjectionStarCover K} {X : M → E} {C O : Set E}
    {g : Diffeomorph IP IP V U ∞} {hB : X ⁻¹' C ⊆ U}
    {π : unitInterval × (X ⁻¹' C) → A.manifold} {η : ℝ}
    {W : J → Set A.manifold} {L : J → Set M} {B : γ → Set M}

/-- The raw image is computed at time zero. Each material set meeting
the closed cut is taken in full into this image throughout the slide.
No inverse is asserted on a smaller prescribed set. -/
public theorem assignment
    (h : HasPrescribedWholeProjectionOn S X C O g hB π η W L B) (hOC : O ⊆ C) :
    ∃ (ι : Type) (_ : Fintype ι) (T : ι → Opens A.manifold)
      (β : Type) (_ : Fintype β) (D : β → Opens M) (P : β → Opens A.manifold),
      IsLabeledDiskComparison S X C O g hB π η W L T D P ∧
      ∀ i, (B i ∩ X ⁻¹' C).Nonempty →
        ∃! j, B i ⊆ D j ∧ (D j : Set M) ⊆ X ⁻¹' O ∧
          (fun x : X ⁻¹' C ↦ π (0, x)) '' (Subtype.val ⁻¹' (D j : Set M)) = P j ∧
          (∀ x : X ⁻¹' C, x.val ∈ B i → ∀ t, π (t, x) ∈ P j) ∧
          ∃ e : Diffeomorph IP IP (D j) (P j) ∞, ∀ x : X ⁻¹' C, ∀ hx : x.val ∈ D j,
            (e ⟨x.val, hx⟩).val = π (1, x) := by
  obtain ⟨ι, hι, T, β, hβ, D, P, hc, ha⟩ := h
  refine ⟨ι, hι, T, β, hβ, D, P, hc, ?_⟩
  intro i hi
  obtain ⟨j, hj⟩ := ha i hi
  obtain ⟨_, hsub, _, ⟨_, _, e, he, _⟩, hraw⟩ := hc.disks.2.2.2.2.2.2 j
  have hπ := hraw (preimage_mono hOC) (Subset.rfl)
  obtain ⟨_, _, _, _, _, _, _, _, _, h1, _⟩ := hc.charts
  refine ⟨j, ⟨hj, hsub, (hπ 0).2, ?_, e, ?_⟩, ?_⟩
  · exact fun x hx t ↦ (hπ t).2.le ⟨x, hj hx, rfl⟩
  · exact fun x hx ↦ (he ⟨x.val, hx⟩).trans (h1 x).symm
  intro k hk
  obtain ⟨x, hx, _⟩ := hi
  exact of_not_not fun hn ↦ disjoint_left.mp (hc.disks.1 hn) (hk.1 hx) (hj hx)

end LeanGeometry.Ilmanen1995.HasPrescribedWholeProjectionOn
