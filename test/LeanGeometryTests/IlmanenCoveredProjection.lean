module

import LeanGeometry.Ilmanen1995.CoveredProjection
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenCoveredProjection

open LeanGeometry.Ilmanen1995
open Metric Set TopologicalSpace

assert_no_sorry ControlledSheetProjection
assert_no_sorry EmbeddedShrinkerChartAtlas.nonempty_controlledSheetProjection
assert_no_sorry ControlledSheetProjection.eq_on_disk
assert_no_sorry ControlledSheetProjection.slide
assert_no_sorry ControlledSheetProjection.slide_mem_ball
assert_no_sorry ControlledSheetProjection.slide_spec
assert_no_sorry ControlledSheetProjection.isCoveredProjection_slide
assert_no_sorry ControlledSheetProjection.exists_coveredProjection
assert_no_sorry IsCoveredProjection
assert_no_sorry IsCoveredProjection.exists_enlargement
assert_no_sorry IsCoveredProjection.isMaterialProjectionOn
assert_no_sorry IsCoveredProjection.hasMaterialProjection

-- For every moving point the initial label and the entire track
-- lie together in a single connected set. This includes time zero.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {ι : Type} {V : Opens A.manifold}
    {F : A.manifold → E} {T : ι → Opens A.manifold} {s : ι → ℝ}
    {b : ι → A.manifold} {L : ℝ} {H : unitInterval × V → A.manifold}
    (h : IsCoveredProjection A F V T s b L H) :
    ∃ W : ι → Set A.manifold, (∀ i, IsPreconnected (W i) ∧ b i ∈ W i ∧
        W i ⊆ A.immersion ⁻¹' ball (A.immersion (b i)) (L * s i)) ∧
      ∀ x : V, (∃ t, H (t, x) ≠ x.val) → ∃ i, x.val ∈ W i ∧ ∀ u, H (u, x) ∈ W i := by
  obtain ⟨W, hw, hin, _⟩ := h.exists_enlargement
  refine ⟨W, fun i ↦ ⟨(hw i).2.1, (hw i).2.2.1 (h.anchor i), (hw i).2.2.2⟩, ?_⟩
  rintro x ⟨t, ht⟩
  by_cases hx : ∃ i, x.val ∈ T i
  · obtain ⟨i, hi⟩ := hx
    exact ⟨i, (hw i).2.2.1 hi, hin i x hi⟩
  exact (ht (h.fixed x (not_exists.mp hx) t)).elim

open Function
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {ι : Type} {V : Opens A.manifold}
    {F : A.manifold → E} {T : ι → Opens A.manifold} {s : ι → ℝ}
    {b : ι → A.manifold} {L : ℝ} {H : unitInterval × V → A.manifold}
    (h : IsCoveredProjection A F V T s b L H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {X : M → E} {U : Opens M}
    (g : Diffeomorph IP IP V U ∞) (he : ∀ y : V, F y.val = X (g y).val)
    {t : Finset ι} {c : ι → E} (hdisj : Pairwise (Disjoint on fun i ↦ (T i : Set A.manifold)))
    (hT : ∀ i, Nonempty (Diffeomorph IP IP (T i) CollaredRegion.modelDisk ∞))
    (hball : ∀ i, ∀ y ∈ T i, i ∈ t ∧ F y ∈ ball (c i) (s i)) {B : Set M} (hB : B ⊆ U) :
    let p := fun u : unitInterval × B ↦ H (u.1, g.symm ⟨u.2.val, hB u.2.property⟩)
    IsMaterialProjectionOn A X g B hB t c s T p ∧ Continuous p ∧
      (∀ x, (∀ i, p (1, x) ∉ T i) → p (0, x) = p (1, x)) := by
  intro p
  have hp := h.isMaterialProjectionOn g he hdisj hT hball hB
  refine ⟨hp, ?_⟩
  obtain ⟨_, _, _, hc, hone, hoff, _⟩ := hp
  refine ⟨hc, ?_⟩
  intro x hx
  have h1 : p (1, x) = (g.symm ⟨x.val, hB x.property⟩).val := hone x
  exact (hoff x (fun i hi ↦ hx i (h1.symm ▸ hi)) 0).trans h1.symm

end LeanGeometryTests.IlmanenCoveredProjection
