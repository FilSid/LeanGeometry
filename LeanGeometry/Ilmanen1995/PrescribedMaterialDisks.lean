module

public import LeanGeometry.Ilmanen1995.LabeledProjection
public import LeanGeometry.Ilmanen1995.PrescribedProjectionDisks

/-! # Whole replacement disks containing prescribed material exceptions -/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set TopologicalSpace
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold}
    {U : Opens M} {V : Opens A.manifold} {J γ : Type}

/-- Every prescribed material set meeting the cut is taken in full, inside
a single enlarged disk. There is no assumption about its own raw image. -/
@[expose] public def HasPrescribedWholeProjectionOn
    (S : A.ProjectionStarCover K) (X : M → E) (C O : Set E)
    (g : Diffeomorph IP IP V U ∞) (hB : X ⁻¹' C ⊆ U)
    (π : unitInterval × (X ⁻¹' C) → A.manifold) (η : ℝ)
    (W : J → Set A.manifold) (L : J → Set M) (B : γ → Set M) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (T : ι → Opens A.manifold)
    (β : Type) (_ : Fintype β) (D : β → Opens M) (P : β → Opens A.manifold),
    IsLabeledDiskComparison S X C O g hB π η W L T D P ∧
      ∀ i, (B i ∩ X ⁻¹' C).Nonempty → ∃ j, B i ⊆ D j

namespace HasPrescribedWholeProjectionOn

variable {S : A.ProjectionStarCover K} {X : M → E} {C O : Set E}
    {g : Diffeomorph IP IP V U ∞} {hB : X ⁻¹' C ⊆ U}
    {π : unitInterval × (X ⁻¹' C) → A.manifold} {η κ : ℝ}
    {W : J → Set A.manifold} {L : J → Set M} {B : γ → Set M}
    (h : HasPrescribedWholeProjectionOn S X C O g hB π η W L B)

include h

public theorem labeled : HasLabeledWholeProjectionOn S X C O g hB π η W L := by
  obtain ⟨ι, hι, T, β, hβ, D, P, hc, _⟩ := h
  exact ⟨ι, hι, T, β, hβ, D, P, hc⟩

public theorem mono (hle : η ≤ κ) :
    HasPrescribedWholeProjectionOn S X C O g hB π κ W L B := by
  obtain ⟨ι, hι, T, β, hβ, D, P, hc, ha⟩ := h
  obtain ⟨c, s, hs, hsum, hrest⟩ := hc.charts
  obtain ⟨hd, hp, hb, hx, hd', hdisk⟩ := hc.disks
  exact ⟨ι, hι, T, β, hβ, D, P, ⟨⟨c, s, hs, hsum.trans_le hle, hrest⟩, hc.subordinate,
    ⟨hd, hp, hb, hx.trans_le hle, hd'.trans_le hle, hdisk⟩, hc.exterior, hc.stars⟩, ha⟩

/-- The material boundary is disjoint from every prescribed exception.
All prescribed sets that meet the closed cut are in its interior. -/
public theorem avoids_boundary (i : γ) (hi : (B i ∩ X ⁻¹' C).Nonempty) :
    B i ⊆ X ⁻¹' O := by
  obtain ⟨_, _, _, _, _, _, _, hc, ha⟩ := h
  obtain ⟨j, hj⟩ := ha i hi
  exact hj.trans (hc.disks.2.2.2.2.2.2 j).2.1

end HasPrescribedWholeProjectionOn

end LeanGeometry.Ilmanen1995
