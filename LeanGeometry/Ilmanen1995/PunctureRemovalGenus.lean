module

public import LeanGeometry.Ilmanen1995.BranchedEndConstruction
public import LeanGeometry.Ilmanen1995.ExhaustionGenusTransfer
public import TauCeti.Geometry.Manifold.Instances.PunctureFilling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Puncture-filling finiteness and genus preservation (Ilmanen 1995, Theorem 1, Step 4)

This module proves the topological finiteness and excision reductions needed to discharge
`hPuncture` in `ExhaustionGenusTransfer.materialTwiceCappedGenus_le_of_puncture_removal`
and `materialTwiceCappedGenus_le_of_defect_le_puncture_removal` on
`X := TauCeti.PunctureFilling φ`:

1. `finite_center_inter_compact`: since `range (PunctureFilling.center φ)` is closed and
   discrete in `X`, its intersection with any compact subset `K ⊆ X` is finite.
2. `finite_center_indices_in_compact`: consequently, `{i : ι | PunctureFilling.center φ i ∈ K}`
   is finite for every compact `K ⊆ X`.
3. `exists_disjoint_closed_disc_radii`: given a finite set `F : Finset ι` of puncture indices
   whose centers lie inside an open subset `W ⊆ X` (e.g. `interior S.carrier`), there exist
   radii `ρ : ι → ℝ` (`0 < ρ i < 1`) such that the closed coordinate discs
   `PunctureFilling.disc φ i '' {z : 𝔻 | ‖(z : ℂ)‖ ≤ ρ i}` lie inside `W` and are pairwise
   disjoint across `F`.
4. `isCompact_preimage_excised`: removing the open coordinate discs
   `PunctureFilling.disc φ i '' {z : 𝔻 | ‖(z : ℂ)‖ < ρ i}` (`i ∈ F`) from a compact set
   `K ⊆ X` containing no other centers yields a compact subset of `Y` under
   `PunctureFilling.incl φ`.
5. `materialTwiceCappedGenus_punctureFilling_le_of_finite_excision` and
   `materialTwiceCappedGenus_punctureFilling_le_of_defect_le_excision`: reduce the global
   genus bound `materialTwiceCappedGenus ∞ (univ : Set (PunctureFilling φ)) ≤ (G : ℕ∞)` to
   excising a single finite set `F : Finset ι` of centers meeting a compact smooth subsurface `S`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻" => Set.Elem (Metric.ball (0 : ℂ) 1)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

section PunctureFiniteness

variable {Y ι : Type*} [TopologicalSpace Y] {φ : ι → 𝔻* → Y}

/-- Any compact subset `K` of `TauCeti.PunctureFilling φ` meets the added puncture locus
`range (PunctureFilling.center φ)` in only finitely many points. -/
public theorem finite_center_inter_compact {K : Set (PunctureFilling φ)} (hK : IsCompact K) :
    (K ∩ range (PunctureFilling.center φ)).Finite := by
  have hKc : IsCompact (K ∩ range (PunctureFilling.center φ)) :=
    hK.inter_right PunctureFilling.isClosed_range_center
  exact hKc.finite (PunctureFilling.isDiscrete_range_center.mono inter_subset_right)

/-- Any compact subset `K` of `TauCeti.PunctureFilling φ` contains only finitely many
distinct puncture center indices `i : ι`. -/
public theorem finite_center_indices_in_compact {K : Set (PunctureFilling φ)} (hK : IsCompact K) :
    {i : ι | PunctureFilling.center φ i ∈ K}.Finite := by
  have hfin : (K ∩ range (PunctureFilling.center φ)).Finite := finite_center_inter_compact hK
  refine hfin.of_injOn (f := PunctureFilling.center φ) ?_ ?_
  · intro i hi
    exact ⟨hi, i, rfl⟩
  · intro i _ j _ hij
    exact PunctureFilling.center_injective hij

/-- Given a finite set `F : Finset ι` of puncture indices whose centers lie inside an open
set `W ⊆ PunctureFilling φ`, there exist radii `ρ : ι → ℝ` (`0 < ρ i < 1`) such that the
closed coordinate discs `disc φ i '' {z : 𝔻 | ‖(z : ℂ)‖ ≤ ρ i}` lie inside `W` and are
pairwise disjoint across `F` (when `PunctureFilling φ` is Hausdorff). -/
public theorem exists_disjoint_closed_disc_radii
    [T2Space (PunctureFilling φ)]
    {F : Finset ι} {W : Set (PunctureFilling φ)} (hW_open : IsOpen W)
    (hFW : ∀ i ∈ F, PunctureFilling.center φ i ∈ W) :
    ∃ ρ : ι → ℝ,
      (∀ i ∈ F, 0 < ρ i ∧ ρ i < 1) ∧
      (∀ i ∈ F, PunctureFilling.disc φ i '' {z : 𝔻 | ‖(z : ℂ)‖ ≤ ρ i} ⊆ W) ∧
      (∀ i ∈ F, ∀ j ∈ F, i ≠ j →
        Disjoint
          (PunctureFilling.disc φ i '' {z : 𝔻 | ‖(z : ℂ)‖ ≤ ρ i})
          (PunctureFilling.disc φ j '' {z : 𝔻 | ‖(z : ℂ)‖ ≤ ρ j})) := by
  classical
  -- Step 1: pairwise disjoint open neighborhoods separating the distinct centers in `F`.
  have hsep : ∃ U : ι → Set (PunctureFilling φ),
      (∀ i ∈ F, IsOpen (U i) ∧ PunctureFilling.center φ i ∈ U i ∧ U i ⊆ W) ∧
      (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (U i) (U j)) := by
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨fun _ ↦ ∅, fun _ h ↦ (Finset.notMem_empty _ h).elim,
        fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | @insert a s ha ih =>
      obtain ⟨U, hU_open, hU_disj⟩ := ih (fun i hi ↦ hFW i (Finset.mem_insert_of_mem hi))
      have hpair : ∀ i : ι, ∃ V₁ V₂ : Set (PunctureFilling φ), i ∈ s →
          IsOpen V₁ ∧ IsOpen V₂ ∧ PunctureFilling.center φ a ∈ V₁ ∧
          PunctureFilling.center φ i ∈ V₂ ∧ Disjoint V₁ V₂ := by
        intro i
        by_cases hi : i ∈ s
        · have hne : PunctureFilling.center φ a ≠ PunctureFilling.center φ i :=
            fun heq ↦ ha (PunctureFilling.center_injective heq ▸ hi)
          obtain ⟨V₁, V₂, h1, h2, h3, h4, h5⟩ := t2_separation hne
          exact ⟨V₁, V₂, fun _ ↦ ⟨h1, h2, h3, h4, h5⟩⟩
        · exact ⟨∅, ∅, fun h ↦ (hi h).elim⟩
      choose V₁ V₂ hV using hpair
      let Ua : Set (PunctureFilling φ) := W ∩ ⋂ i ∈ s, V₁ i
      let U' : ι → Set (PunctureFilling φ) := fun i ↦
        if i ∈ s then U i ∩ V₂ i else if i = a then Ua else ∅
      have hUa_open : IsOpen Ua :=
        hW_open.inter (isOpen_biInter_finset fun i hi ↦ (hV i hi).1)
      have ha_mem : PunctureFilling.center φ a ∈ Ua :=
        ⟨hFW a (Finset.mem_insert_self a s),
          mem_iInter₂.mpr fun i hi ↦ (hV i hi).2.2.1⟩
      refine ⟨U', ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · simp only [U', ha, ite_false, ite_true]
          exact ⟨hUa_open, ha_mem, inter_subset_left⟩
        · simp only [U', his, ite_true]
          obtain ⟨hUo, hUc, hUW⟩ := hU_open i his
          exact ⟨hUo.inter (hV i his).2.1, ⟨hUc, (hV i his).2.2.2.1⟩,
            inter_subset_left.trans hUW⟩
      · intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with rfl | his
        · rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact (hij rfl).elim
          · simp only [U', ha, ite_false, ite_true, hjs]
            rw [Set.disjoint_left]
            intro x hxa hxj
            have hx1 : x ∈ V₁ j := mem_iInter₂.mp hxa.2 j hjs
            exact Set.disjoint_left.mp (hV j hjs).2.2.2.2 hx1 hxj.2
        · rcases Finset.mem_insert.mp hj with rfl | hjs
          · simp only [U', his, ite_true, ha, ite_false]
            rw [Set.disjoint_left]
            intro x hxi hxa
            have hx1 : x ∈ V₁ i := mem_iInter₂.mp hxa.2 i his
            exact Set.disjoint_left.mp (hV i his).2.2.2.2 hx1 hxi.2
          · simp only [U', his, hjs, ite_true]
            exact (hU_disj i his j hjs hij).mono inter_subset_left inter_subset_left
  obtain ⟨U, hU_prop, hU_disj⟩ := hsep
  -- Step 2: shrink each coordinate disc `disc φ i` to sit inside `U i`.
  have hpick : ∀ i : ι, ∃ r : ℝ, i ∈ F →
      0 < r ∧ r < 1 ∧
      PunctureFilling.disc φ i '' {z : 𝔻 | ‖(z : ℂ)‖ ≤ r} ⊆ U i := by
    intro i
    by_cases hi : i ∈ F
    · have hcont_i : Continuous (PunctureFilling.disc φ i) := PunctureFilling.continuous_disc i
      have hopen_pre : IsOpen (PunctureFilling.disc φ i ⁻¹' U i) :=
        (hU_prop i hi).1.preimage hcont_i
      have h0_mem : (0 : 𝔻) ∈ PunctureFilling.disc φ i ⁻¹' U i := by
        change PunctureFilling.disc φ i 0 ∈ U i
        rw [PunctureFilling.disc_zero]
        exact (hU_prop i hi).2.1
      rw [Metric.isOpen_iff] at hopen_pre
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := hopen_pre 0 h0_mem
      let r : ℝ := min (δ / 2) (1 / 2)
      have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
      have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      refine ⟨r, fun _ ↦ ⟨hr_pos, hr_lt1, ?_⟩⟩
      rintro _ ⟨z, hz, rfl⟩
      apply hδ_sub
      change dist (z : ℂ) (0 : ℂ) < δ
      rw [dist_zero_right]
      exact lt_of_le_of_lt hz (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    · exact ⟨1 / 2, fun h ↦ (hi h).elim⟩
  choose ρ hρ using hpick
  refine ⟨ρ, fun i hi ↦ ⟨(hρ i hi).1, (hρ i hi).2.1⟩,
    fun i hi ↦ (hρ i hi).2.2.trans (hU_prop i hi).2.2,
    fun i hi j hj hij ↦ (hU_disj i hi j hj hij).mono (hρ i hi).2.2 (hρ j hj).2.2⟩

/-- Removing the open coordinate discs `disc φ i '' {z : 𝔻 | ‖(z : ℂ)‖ < ρ i}` (`i ∈ F`)
from a compact set `K ⊆ PunctureFilling φ` that contains no other puncture centers leaves a
compact preimage under `PunctureFilling.incl φ` in `Y`. -/
public theorem isCompact_preimage_excised
    (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    {K : Set (PunctureFilling φ)} (hK : IsCompact K)
    {F : Finset ι} {ρ : ι → ℝ} (hρ_pos : ∀ i ∈ F, 0 < ρ i)
    (hF_cover : ∀ i : ι, PunctureFilling.center φ i ∈ K → i ∈ F) :
    let K_exc : Set (PunctureFilling φ) :=
      K \ ⋃ i ∈ F, PunctureFilling.disc φ i '' {z : 𝔻 | ‖(z : ℂ)‖ < ρ i}
    IsCompact (PunctureFilling.incl φ ⁻¹' K_exc) := by
  intro K_exc
  have hφ_cont : ∀ i, Continuous (φ i) := fun i ↦ (hφ_emb i).continuous
  have hopen_union : IsOpen (⋃ i ∈ F, PunctureFilling.disc φ i '' {z : 𝔻 | ‖(z : ℂ)‖ < ρ i}) := by
    refine isOpen_biUnion fun i _ ↦ ?_
    have hball_open : IsOpen {z : 𝔻 | ‖(z : ℂ)‖ < ρ i} :=
      isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
    exact (PunctureFilling.isOpenEmbedding_disc hφ_cont (hφ_emb i)).isOpenMap _ hball_open
  have hK_exc_compact : IsCompact K_exc := hK.diff hopen_union
  have hsub_range : K_exc ⊆ range (PunctureFilling.incl φ) := by
    intro x hx
    induction x using PunctureFilling.induction with
    | incl y => exact mem_range_self y
    | center i =>
      have hiF : i ∈ F := hF_cover i hx.1
      exfalso
      apply hx.2
      refine mem_iUnion₂.mpr ⟨i, hiF, 0, ?_, PunctureFilling.disc_zero i⟩
      change ‖(0 : ℂ)‖ < ρ i
      rw [norm_zero]
      exact hρ_pos i hiF
  exact (PunctureFilling.isOpenEmbedding_incl hφ_cont).isInducing.isCompact_preimage'
    hK_exc_compact hsub_range

end PunctureFiniteness

section PunctureGenusReduction

/-- **Exact finite-excision genus reduction on `PunctureFilling φ`**:
Since every compact smooth subsurface `S` of `X := PunctureFilling φ` meets only finitely
many puncture centers `F : Finset ι`, `materialTwiceCappedGenus ∞ (univ : Set X) ≤ (G : ℕ∞)`
follows once each such finite set `F` can be excised to produce a compact smooth subsurface
`S'` of `Y` with the same component count, `+ F.card` boundary components, and `- F.card`
Euler characteristic. -/
public theorem materialTwiceCappedGenus_punctureFilling_le_of_finite_excision
    {Y ι : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {φ : ι → 𝔻* → Y} (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    {G : ℕ}
    [ChartedSpace Plane Y]
    (hY : materialTwiceCappedGenus ∞ (univ : Set Y) ≤ (G : ℕ∞))
    (hExcise :
      letI : ChartedSpace Plane (PunctureFilling φ) :=
        @chartedSpacePlaneOfComplex (PunctureFilling φ) _ (PunctureFilling.chartedSpace hφ_emb)
      ∀ (S : CompactSmoothSubsurface (PunctureFilling φ) ∞) (F : Finset ι),
        (∀ i : ι, PunctureFilling.center φ i ∈ S.carrier ↔ i ∈ F) →
        ∃ S' : CompactSmoothSubsurface Y ∞,
          Nat.card (ConnectedComponents S'.carrier) = Nat.card (ConnectedComponents S.carrier) ∧
          Nat.card (ConnectedComponents S'.boundary) =
            Nat.card (ConnectedComponents S.boundary) + F.card ∧
          materialEulerCharacteristic S'.carrier =
            materialEulerCharacteristic S.carrier - (F.card : ℤ)) :
    let X := PunctureFilling φ
    let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
    let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    @materialTwiceCappedGenus X _ pX ∞ (univ : Set X) ≤ (G : ℕ∞) := by
  intro X cX pX
  let _ : ChartedSpace Plane X := pX
  refine materialTwiceCappedGenus_le_of_puncture_removal hY fun S ↦ ?_
  have hfin : {i : ι | PunctureFilling.center φ i ∈ S.carrier}.Finite :=
    finite_center_indices_in_compact S.isCompact_carrier
  let F : Finset ι := hfin.toFinset
  have hF_iff : ∀ i : ι, PunctureFilling.center φ i ∈ S.carrier ↔ i ∈ F :=
    fun i ↦ (hfin.mem_toFinset).symm
  obtain ⟨S', hc, hb, hχ⟩ := hExcise S F hF_iff
  exact ⟨S', F.card, hc, hb, hχ⟩

/-- **Relaxed defect-inequality finite-excision genus reduction on `PunctureFilling φ`**:
Strictly weaker than `materialTwiceCappedGenus_punctureFilling_le_of_finite_excision` —
requires only `S.twiceEulerDefect ≤ S'.twiceEulerDefect`. -/
public theorem materialTwiceCappedGenus_punctureFilling_le_of_defect_le_excision
    {Y ι : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {φ : ι → 𝔻* → Y} (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    {G : ℕ}
    [ChartedSpace Plane Y]
    (hY : materialTwiceCappedGenus ∞ (univ : Set Y) ≤ (G : ℕ∞))
    (hExcise :
      letI : ChartedSpace Plane (PunctureFilling φ) :=
        @chartedSpacePlaneOfComplex (PunctureFilling φ) _ (PunctureFilling.chartedSpace hφ_emb)
      ∀ (S : CompactSmoothSubsurface (PunctureFilling φ) ∞) (F : Finset ι),
        (∀ i : ι, PunctureFilling.center φ i ∈ S.carrier ↔ i ∈ F) →
        ∃ S' : CompactSmoothSubsurface Y ∞,
          S.twiceEulerDefect ≤ S'.twiceEulerDefect) :
    let X := PunctureFilling φ
    let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
    let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    @materialTwiceCappedGenus X _ pX ∞ (univ : Set X) ≤ (G : ℕ∞) := by
  intro X cX pX
  let _ : ChartedSpace Plane X := pX
  refine materialTwiceCappedGenus_le_of_defect_le_puncture_removal hY fun S ↦ ?_
  have hfin : {i : ι | PunctureFilling.center φ i ∈ S.carrier}.Finite :=
    finite_center_indices_in_compact S.isCompact_carrier
  let F : Finset ι := hfin.toFinset
  have hF_iff : ∀ i : ι, PunctureFilling.center φ i ∈ S.carrier ↔ i ∈ F :=
    fun i ↦ (hfin.mem_toFinset).symm
  exact hExcise S F hF_iff

end PunctureGenusReduction

end LeanGeometry.Ilmanen1995
