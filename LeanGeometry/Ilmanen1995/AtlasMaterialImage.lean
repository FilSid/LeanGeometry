module

public import LeanGeometry.Ilmanen1995.AtlasMaterialSurjectivity
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.MetricSpace.Thickening

/-! # Coverage by the image of a repaired lift

For Ilmanen (1995), Theorem 1(iii), pp. 24–25, the chart labels need only hold
off the balls containing the modified disks. Small displacement on the whole
domain supplies relative closedness over the inner window.
-/

namespace LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

open Filter Function Set MeasureTheory Topology TopologicalSpace ProperImmersedSurfaceSlice
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

/-- Over the smaller ambient open set, every image point already comes
from a compact part of the domain. -/
private theorem isOpen_material_diff_of_near [T2Space M] {U K' : Set E}
    (hU : IsOpen U) (hK' : IsCompact K') (hK'Q : K' ⊆ Qᶜ)
    {δ : ℝ} (hδ : Metric.thickening δ (closure U) ⊆ interior K')
    (X : ProperImmersedSurfaceSlice M E)
    (V : Opens D.atlas.manifold) (B : Opens M) (e : Diffeomorph IP IP V B ∞)
    (hV : D.atlas.immersion ⁻¹' K' ⊆ V)
    (hdist : ∀ w : V, dist (X.position (e w).val) (D.atlas.immersion w.val) < δ) :
    IsOpen (X.position ⁻¹' U \ (B : Set M)) := by
  let L : Set V := Subtype.val ⁻¹' (D.atlas.immersion ⁻¹' K')
  have hL : IsCompact L := by
    rw [Subtype.isCompact_iff, show Subtype.val '' L = D.atlas.immersion ⁻¹' K' from
      (Subtype.image_preimage_val _ _).trans (inter_eq_self_of_subset_right hV)]
    exact D.isCompact_preimage K' hK' hK'Q
  let g : V → M := fun w ↦ (e w).val
  have hg : Continuous g := continuous_subtype_val.comp e.continuous
  have hi : X.position ⁻¹' U \ (B : Set M) = X.position ⁻¹' U \ g '' L := by
    refine Subset.antisymm (sdiff_subset_sdiff_right ?_) ?_
    · rintro _ ⟨w, _, rfl⟩
      exact (e w).property
    · rintro x ⟨hx, hn⟩
      refine ⟨hx, fun hxB ↦ ?_⟩
      obtain ⟨w, hw⟩ := e.surjective ⟨x, hxB⟩
      have hwe : (e w).val = x := congrArg Subtype.val hw
      refine hn ⟨w, ?_, hwe⟩
      apply interior_subset (hδ (Metric.mem_thickening_iff.mpr ?_))
      refine ⟨X.position x, subset_closure hx, ?_⟩
      rw [← hwe, dist_comm]
      exact hdist w
  rw [hi]
  exact (hU.preimage X.proper.continuous).sdiff (hL.image hg).isClosed

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {Λ : Measure E} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {H : ℝ → ℝ}

/-- A diffeomorphism from an open neighbourhood of the larger compact
preimage covers all the material over the inner compact set, provided
the displacement is small and the labels agree away from a family of
balls of small total diameter. Neither the map nor the balls need be
chosen before the slice index. -/
public theorem exists_material_image_cover {J : Type*} {U : Set E}
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C H)
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    {K K' : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hK' : IsCompact K') (hK'Q : K' ⊆ Qᶜ) (hUK' : closure U ⊆ interior K')
    (O : J → Set D.atlas.manifold) (label : J → D.atlas.ι)
    (ho : ∀ j, IsOpen (O j)) (hcov : D.atlas.immersion ⁻¹' U ⊆ ⋃ j, O j)
    (hsub : ∀ j, O j ⊆ range (D.atlas.ιMap (label j))) :
    ∃ ζ > 0, ∃ η > 0, ∀ᶠ k in atTop, let X := S (D.diag k)
      ∀ (V : Opens D.atlas.manifold) (B : Opens M) (e : Diffeomorph IP IP V B ∞),
        D.atlas.immersion ⁻¹' K' ⊆ V →
        (∀ w : V, dist (X.position (e w).val) (D.atlas.immersion w.val) < ζ) →
      ∀ {ι : Type} (t : Finset ι) (z : ι → E) (s : ι → ℝ),
        (∀ j ∈ t, 0 ≤ s j) → (∑ j ∈ t, 2 * s j) < η →
        (∀ j, ∀ w : V, w.val ∈ O j → D.atlas.immersion w.val ∈ U →
          D.atlas.immersion w.val ∉ ⋃ v ∈ t, Metric.closedBall (z v) (s v) →
          (e w).val ∈ D.compSet (label j) k) →
        X.position ⁻¹' K ⊆ B := by
  classical
  have hUK : U ⊆ K' := subset_closure.trans (hUK'.trans interior_subset)
  have hcl : IsCompact (closure U) :=
    hK'.of_isClosed_subset isClosed_closure (hUK'.trans interior_subset)
  obtain ⟨δ, hδ, ht⟩ := hcl.exists_thickening_subset_open isOpen_interior hUK'
  obtain ⟨ζ, hζ, η, hη, hev⟩ := D.exists_material_surjectivity h hsel hnested hK hU hKU
    (hUK.trans hK'Q) O label ho hcov hsub
  refine ⟨min ζ δ, lt_min hζ hδ, η, hη, ?_⟩
  filter_upwards [hev] with k hk
  intro X V B e hV hdist ι t z s hs hsum hlab x hx
  have hrel := D.isOpen_material_diff_of_near hU hK' hK'Q ht X V B e hV
    (fun w ↦ (hdist w).trans_le (min_le_right _ _))
  let L := D.atlas.immersion ⁻¹' (U \ ⋃ v ∈ t, Metric.closedBall (z v) (s v))
  have hL : L ⊆ V := (preimage_mono (sdiff_subset.trans hUK)).trans hV
  let Φ : D.atlas.manifold → M := fun w ↦ if hw : w ∈ V then (e ⟨w, hw⟩).val else x
  have hΦ (w : D.atlas.manifold) (hw : w ∈ L) : Φ w = (e ⟨w, hL hw⟩).val :=
    dite_eq_left (hL hw)
  refine hk B B.isOpen hrel L Φ ?_ ?_ ?_ t z s hs hsum (fun _ hu hoff ↦ ⟨hu, hoff⟩) hx
  · rintro _ ⟨w, hw, rfl⟩
    rw [hΦ w hw]
    exact (e _).property
  · rintro j w ⟨hw, hwo⟩
    rw [hΦ w hw]
    exact hlab j ⟨w, hL hw⟩ hwo hw.1 hw.2
  · intro w hw
    rw [hΦ w hw]
    exact (hdist _).trans_le (min_le_left _ _)

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData
