module

import LeanGeometry.Ilmanen1995.AtlasProjectionStars
import LeanGeometry.Ilmanen1995.AtlasProjectionHomotopy
import Mathlib.Util.AssertNoSorry

/-! Integration checks for the witnesses at `AtlasProjectionHomotopy.lean:43`.
No uniqueness of projections from unrelated existential witnesses is used. -/

namespace LeanGeometryTests.IlmanenAtlasProjectionStars

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Filter Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) {K : Set A.manifold}

assert_no_sorry ProjectionStarCover
assert_no_sorry exists_projectionStarCover_of_uniform
assert_no_sorry nonempty_projectionStarCover
assert_no_sorry ProjectionStarCover.closure_patch_subset
assert_no_sorry ProjectionStarCover.union_subset_windows
assert_no_sorry ProjectionStarCover.formula_immersion
assert_no_sorry ProjectionStarCover.isEmbedding_window
assert_no_sorry ProjectionStarCover.formula_ne_of_same_image
assert_no_sorry ProjectionStarCover.nearest_on_pair
assert_no_sorry ProjectionStarCover.eqOn_thickening_of_overlap
assert_no_sorry ProjectionStarCover.eqOn_of_material_overlap
assert_no_sorry ProjectionStarCover.eventually_eqOn_of_frequently_material_overlap

namespace ProjectionStarsTest

/-- Keep the original `P`, `ε` and straight-displacement homotopy definition.
Its time-zero map is computed on a finite open cover by formulas agreeing
on unions, with labels supplied by the caller. -/
theorem homotopyZero (hK : IsCompact K) :
    ∃ ε > 0, ∃ (P : A.manifold → E → A.manifold) (C : A.ProjectionStarCover K),
      C.project = P ∧ C.radius = ε ∧
      ∀ {X : Type*} [TopologicalSpace X] (f : X → A.manifold) (F : X → E),
        Continuous f → (∀ x, f x ∈ K) → (∀ x, dist (F x) (A.immersion (f x)) < ε) →
        let G := A.immersion ∘ f
        let Z (u : unitInterval × X) := G u.2 + (1 - (u.1 : ℝ)) • (F u.2 - G u.2)
        let H (u : unitInterval × X) := P (f u.2) (Z u)
        let D (i : K) := f ⁻¹' C.patch i
        (univ : Set X) ⊆ ⋃ i ∈ C.centers, D i ∧
        (∀ i, IsOpen (D i) ∧ EqOn (fun x ↦ H (0, x)) (C.formula i ∘ F) (D i)) ∧
        ∀ i j, (D i ∩ D j).Nonempty → EqOn (C.formula i) (C.formula j) (F '' (D i ∪ D j)) := by
  obtain ⟨ε, hε, P, s, V, U, p, hcov, h⟩ := A.exists_uniform_nearest_projection hK
  obtain ⟨C, hP, hr⟩ := A.exists_projectionStarCover_of_uniform hK hε P s V U p hcov h
  refine ⟨ε, hε, P, C, hP, hr, ?_⟩
  intro X _ f F hf hfK hclose G Z H D
  have hd (x) : dist (F x) (A.immersion (f x)) < C.radius := hr.symm ▸ hclose x
  have hD (i) : MapsTo f (D i) (C.patch i) := fun _ hx ↦ hx
  refine ⟨?_, ?_, fun i j hij ↦ C.eqOn_of_material_overlap (hD i) (hD j) hij (fun x _ ↦ hd x)⟩
  · intro x _
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (C.cover (hfK x))
    exact mem_iUnion₂.mpr ⟨i, hi, hxi⟩
  · intro i
    refine ⟨(C.isOpen_patch i).preimage hf, ?_⟩
    intro x hx
    have hz : Z (0, x) = F x := by simp [Z]
    change P (f x) (Z (0, x)) = C.formula i (F x)
    rw [hz, ← hP]
    exact (C.on_window i _ (C.closure_patch_subset i (subset_closure (hD i hx))) _
      (mem_ball.mpr (hd x))).1

/-- One late threshold for all frequently intersecting pairs of material
domains in the finite cover, allowing the source to vary with `k`. -/
theorem simultaneous (hK : IsCompact K) :
    ∃ C : A.ProjectionStarCover K, ∀ {M : ℕ → Type*} (D : ∀ k, K → Set (M k))
        (f : ∀ k, M k → A.manifold) (F : ∀ k, M k → E),
      (∀ᶠ k in atTop, ∀ i ∈ C.centers, MapsTo (f k) (D k i) (C.patch i)) →
      (∀ᶠ k in atTop, ∀ x, dist (F k x) (A.immersion (f k x)) < C.radius) →
      ∀ᶠ k in atTop, ∀ i ∈ C.centers, ∀ j ∈ C.centers,
        (∃ᶠ n in atTop, (D n i ∩ D n j).Nonempty) →
          EqOn (C.formula i) (C.formula j) (F k '' (D k i ∪ D k j)) := by
  obtain ⟨C⟩ := A.nonempty_projectionStarCover hK
  refine ⟨C, ?_⟩
  intro M D f F hpatch hclose
  refine (eventually_all_finite C.centers.finite_toSet).mpr fun i hi ↦
    (eventually_all_finite C.centers.finite_toSet).mpr fun j hj ↦ ?_
  by_cases hm : ∃ᶠ n in atTop, (D n i ∩ D n j).Nonempty
  · have h := C.eventually_eqOn_of_frequently_material_overlap (F := F)
      (hpatch.mono fun k hk ↦ ⟨hk i hi, hk j hj⟩) hm
      (hclose.mono fun k hk x _ ↦ hk x)
    exact h.mono fun _ hk _ ↦ hk
  · exact Eventually.of_forall fun _ hx ↦ (hm hx).elim

assert_no_sorry homotopyZero
assert_no_sorry simultaneous

end ProjectionStarsTest

end LeanGeometryTests.IlmanenAtlasProjectionStars
