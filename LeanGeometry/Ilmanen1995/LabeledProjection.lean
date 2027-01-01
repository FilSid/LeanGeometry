module

public import LeanGeometry.Ilmanen1995.MaterialCutFamily
public import LeanGeometry.Ilmanen1995.MaterialProjectionStars

/-! # The same labeled projection and its two disk families

Ilmanen (1995), pp. 23–25. The chart exceptions used to glue the lift
pull back to open disks on the material surface. Each active disk lies
in a whole replacement disk. The latter can contain several chart
exceptions. The raw projection is only required to map the enlarged
disk onto the stated image. The endpoint supplies the diffeomorphism.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold}
    {U : Opens M} {V : Opens A.manifold} {J ι β : Type}

/-- Keep both indexed disk families, the same slide and all the locally
applicable material labels. The exterior agreement holds on a neighborhood
of each exterior point, even at the seams. -/
public structure IsLabeledDiskComparison
    (S : A.ProjectionStarCover K) (X : M → E) (C O : Set E)
    (g : Diffeomorph IP IP V U ∞) (hB : X ⁻¹' C ⊆ U)
    (π : unitInterval × (X ⁻¹' C) → A.manifold) (η : ℝ)
    (W : J → Set A.manifold) (L : J → Set M)
    [Fintype ι] (T : ι → Opens A.manifold)
    [Fintype β] (D : β → Opens M) (P : β → Opens A.manifold) : Prop where
  charts : ∃ (c : ι → E) (s : ι → ℝ), (∀ i, 0 < s i) ∧ (∑ i, 2 * s i) < η ∧
    (∀ z ∈ C \ O, ∀ i ∈ Finset.univ, z ∉ closedBall (c i) (s i)) ∧
    IsMaterialProjectionOn A X g (X ⁻¹' C) hB Finset.univ c s T π
  subordinate : HasMergedProjectionDisks.SubordinatesMaterialDisks (A := A) g (X ⁻¹' C) T D P
  disks : IsWholeMaterialDiskFamily A X C O g.symm π η D P
  exterior : ∀ y : V, (∀ i, y.val ∉ T i) → ∀ᶠ z in 𝓝 y,
    (∀ u, z.val ∈ W u → (g z).val ∈ L u) ∧
    X (g z).val - A.immersion z.val ∈ TauCeti.normalSubspace IP A.immersion z.val
  stars : ∃ H, HasMaterialProjectionStars S X g H ∧
    ∀ t x, π (t, x) = H (t, g.symm ⟨x.val, hB x.property⟩)

/-- Existential form for transporting through the choice of cut levels. -/
@[expose] public def HasLabeledWholeProjectionOn
    (S : A.ProjectionStarCover K) (X : M → E) (C O : Set E)
    (g : Diffeomorph IP IP V U ∞) (hB : X ⁻¹' C ⊆ U)
    (π : unitInterval × (X ⁻¹' C) → A.manifold) (η : ℝ)
    (W : J → Set A.manifold) (L : J → Set M) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (T : ι → Opens A.manifold)
    (β : Type) (_ : Fintype β) (D : β → Opens M) (P : β → Opens A.manifold),
    IsLabeledDiskComparison S X C O g hB π η W L T D P

variable {S : A.ProjectionStarCover K} {X : M → E} {C O : Set E}
    {g : Diffeomorph IP IP V U ∞} {hB : X ⁻¹' C ⊆ U}
    {π : unitInterval × (X ⁻¹' C) → A.manifold} {η κ : ℝ}
    {W : J → Set A.manifold} {L : J → Set M}

public theorem HasLabeledWholeProjectionOn.mono
    (h : HasLabeledWholeProjectionOn S X C O g hB π η W L) (hle : η ≤ κ) :
    HasLabeledWholeProjectionOn S X C O g hB π κ W L := by
  obtain ⟨ι, hι, T, β, hβ, D, P, hc⟩ := h
  obtain ⟨c, s, hs, hsum, hrest⟩ := hc.charts
  obtain ⟨hd, hp, hb, hx, ha, hdisk⟩ := hc.disks
  exact ⟨ι, hι, T, β, hβ, D, P, ⟨c, s, hs, hsum.trans_le hle, hrest⟩, hc.subordinate,
    ⟨hd, hp, hb, hx.trans_le hle, ha.trans_le hle, hdisk⟩, hc.exterior, hc.stars⟩

end LeanGeometry.Ilmanen1995
