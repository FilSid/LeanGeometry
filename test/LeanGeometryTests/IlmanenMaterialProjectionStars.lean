module

import LeanGeometry.Ilmanen1995.MaterialProjectionStars
import LeanGeometry.Ilmanen1995.MaterialStars
import Mathlib.Util.AssertNoSorry

/-! The same finite family of ambient formulas gives the time-zero projection
on every cut of every sufficiently late material domain. -/

namespace LeanGeometryTests.IlmanenMaterialProjectionStars

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
open Filter Set TopologicalSpace Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

assert_no_sorry ProjectionStarCover.materialPatch
assert_no_sorry ProjectionStarCover.isOpen_materialPatch
assert_no_sorry ProjectionStarCover.materialPatch_subset
assert_no_sorry ProjectionStarCover.mem_materialPatch
assert_no_sorry ProjectionStarCover.materialPatch_cover
assert_no_sorry ProjectionStarCover.overlap_of_materialPatch_overlap
assert_no_sorry HasMaterialProjectionStars
assert_no_sorry ControlledSheetProjection.hasMaterialProjectionStars
assert_no_sorry HasMaterialProjectionStars.on_patch
assert_no_sorry HasMaterialProjectionStars.on_cut
assert_no_sorry HasMaterialProjectionStars.eqOn_union
assert_no_sorry HasMaterialProjectionStars.eq_of_on_cut
assert_no_sorry ProjectionStarCover.eventually_material_eqOn
assert_no_sorry ProjectionStarCover.exists_material_core_cover

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold}

theorem material_projection (q : ControlledSheetProjection A K) (hK : IsCompact K)
    {S : Set E} (hS : IsCompact S) :
    ∃ (C : A.ProjectionStarCover K) (t : Finset K), t ⊆ C.centers ∧
    ∃ ε > 0, ∀ {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)]
      [∀ n, ChartedSpace (ℝ × ℝ) (M n)]
      (V : ℕ → Opens A.manifold) (U : ∀ n, Opens (M n))
      (X : ∀ n, M n → E) (g : ∀ n, Diffeomorph IP IP (V n) (U n) ∞) (F : ℕ → A.manifold → E),
      (∀ᶠ n in atTop, (V n : Set A.manifold) ⊆ K ∧ A.immersion ⁻¹' S ⊆ V n ∧
        X n ⁻¹' S ⊆ U n ∧ (∀ y : V n, F n y.val = X n (g n y).val) ∧
        (∀ y ∈ V n, dist (F n y) (A.immersion y) < ε)) →
      let D := fun n ↦ C.materialPatch (g n)
      ∀ᶠ n in atTop,
        (∀ i ∈ t, IsOpen (D n i) ∧ (D n i).Nonempty) ∧
        X n ⁻¹' S ⊆ ⋃ i ∈ t, D n i ∧
        (∀ i j, (∃ᶠ m in atTop, (D m i ∩ D m j).Nonempty) →
          EqOn (C.formula i) (C.formula j) (X n '' (D n i ∪ D n j))) ∧
        ∀ (B : Set (M n)) (hB : B ⊆ U n),
          let f := fun x : B ↦ ((g n).symm ⟨x.val, hB x.property⟩).val
          ∀ p : B → A.manifold,
            (∀ i ∈ C.centers, EqOn p (fun x ↦ C.formula i (X n x.val))
              (Subtype.val ⁻¹' D n i)) ↔ p = fun x ↦ q.slide 0 (f x) (F n (f x)) := by
  obtain ⟨C, hP, hr⟩ := q.exists_projectionStarCover hK
  obtain ⟨δ, hδ, t, ht, hcover⟩ := C.exists_material_core_cover hK hS
  refine ⟨C, t, ht, min δ q.radius, lt_min hδ q.pos, ?_⟩
  intro M _ _ V U X g F h D
  let H := fun n (u : unitInterval × V n) ↦ q.slide u.1 u.2.val (F n u.2.val)
  have hh : ∀ᶠ n in atTop, HasMaterialProjectionStars C (X n) (g n) (H n) := by
    filter_upwards [h] with n hn
    exact q.hasMaterialProjectionStars hP hr hn.1 (g n) hn.2.2.2.1
      (fun y hy ↦ (lt_min_iff.mp (hn.2.2.2.2 y hy)).2)
  filter_upwards [h, hh, C.eventually_material_eqOn hh] with n hn hs heq
  obtain ⟨hV, hL, hU, hF, hd⟩ := hn
  obtain ⟨hlive, hcore⟩ := hcover (X n) (g n) hV hL (fun y ↦ by
    rw [← hF]
    exact (lt_min_iff.mp (hd _ y.property)).1)
  refine ⟨fun i hi ↦ ⟨C.isOpen_materialPatch _ _, hlive i hi⟩,
    (subset_inter hU Subset.rfl).trans hcore, heq, ?_⟩
  intro B hB f p
  refine ⟨hs.eq_of_on_cut hB, ?_⟩
  rintro rfl i _
  exact (hs.on_cut hB).2 i

/-- The nearest formula used near a boundary point of a material cut can
be chosen from the fixed finite list. -/
theorem nearest_at_cut {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    {V : Opens A.manifold} {U : Opens M} {C : A.ProjectionStarCover K}
    {X : M → E} {g : Diffeomorph IP IP V U ∞} {H : unitInterval × V → A.manifold}
    (h : HasMaterialProjectionStars C X g H) {B : Set M} (hB : B ⊆ U) (x : B) :
    let f := fun y : B ↦ g.symm ⟨y.val, hB y.property⟩
    let p := fun y ↦ H (0, f y)
    ∃ i ∈ C.centers, IsOpen (C.sheet i) ∧ (f x).val ∈ C.sheet i ∧
      ContMDiffAt 𝓘(ℝ, E) IP ∞ (C.formula i) (X x.val) ∧
      ∀ᶠ y in 𝓝 x, p y = C.formula i (X y.val) ∧ p y ∈ C.sheet i ∧
        X y.val - A.immersion (p y) ∈ TauCeti.normalSubspace IP A.immersion (p y) ∧
        ∀ w ∈ C.sheet i, w ≠ p y →
          dist (X y.val) (A.immersion (p y)) < dist (X y.val) (A.immersion w) := by
  intro f p
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp ((h.on_cut hB).1 x.property)
  obtain ⟨hm, _, hd, _⟩ := h.on_patch i hx
  refine ⟨i, hi, C.isOpen_sheet i, hm, hd, ?_⟩
  filter_upwards [((C.isOpen_materialPatch g i).preimage continuous_subtype_val).eventually_mem
    (show x ∈ Subtype.val ⁻¹' C.materialPatch g i from hx)] with y hy
  obtain ⟨_, he, _, hs⟩ := h.on_patch i hy
  exact ⟨he, hs⟩

assert_no_sorry material_projection
assert_no_sorry nearest_at_cut

end LeanGeometryTests.IlmanenMaterialProjectionStars
