module

public import LeanGeometry.Ilmanen1995.AtlasNearestPoint
import LeanGeometry.Ilmanen1995.AtlasGenusLocalNormalLift
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Choose

/-! # A common projection radius over compact parts of the shrinker atlas

For (24) on p. 24 of Ilmanen (1995), choose a finite cover in the parameter
space. Shrink each patch before comparing on compact overlaps. The radius
works on every overlap and on every point of the patches, even when the
immersion is not one-to-one on the compact set.
-/

namespace LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Filter Function Metric Set Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E)

/-- The first argument of `P` specifies the sheet. On each patch `V i` a single smooth
function of the ambient point computes `P`, with strict minimality on the larger
patch `U i`. All radii, including the one for recovery along normals, are uniform. -/
public theorem exists_uniform_nearest_projection {K : Set A.manifold} (hK : IsCompact K) :
    ∃ ε > 0, ∃ (P : A.manifold → E → A.manifold) (s : Finset A.manifold)
        (V U : A.manifold → Set A.manifold) (p : A.manifold → E → A.manifold),
      K ⊆ ⋃ i ∈ s, V i ∧ ∀ i ∈ s, IsOpen (V i) ∧ V i ⊆ U i ∧ IsOpen (U i) ∧
        ∀ x ∈ V i, ∀ z ∈ ball (A.immersion x) ε,
          P x z = p i z ∧ ContMDiffAt 𝓘(ℝ, E) IP ∞ (p i) z ∧ P x z ∈ U i ∧
          z - A.immersion (P x z) ∈ TauCeti.normalSubspace IP A.immersion (P x z) ∧
          (∀ w ∈ U i, w ≠ P x z →
            dist z (A.immersion (P x z)) < dist z (A.immersion w)) ∧
          (z - A.immersion x ∈ TauCeti.normalSubspace IP A.immersion x → P x z = x) := by
  classical
  let : LocallyCompactSpace A.manifold := ChartedSpace.locallyCompactSpace (ℝ × ℝ) A.manifold
  choose U t p δ hU hx _ ht him hδ hp hl hn using
    fun x : A.manifold ↦ A.exists_nearest_projection_on_sheet isOpen_univ (mem_univ x)
  choose C hC hxC hsub using fun x ↦ exists_compact_subset (hU x) (hx x)
  let V (x) := interior (C x)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V (fun _ ↦ isOpen_interior)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hxC x⟩)
  have hball (i) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < δ i ∧
      ∀ x ∈ V i, ball (A.immersion x) ε ⊆ t i := by
    obtain ⟨r, hr, h⟩ := ((hC i).image A.continuous_immersion).exists_thickening_subset_open
      (ht i) ((image_mono (hsub i)).trans (him i))
    filter_upwards [Ioo_mem_nhdsGT (hδ i), Ioo_mem_nhdsGT hr] with ε hε hεr
    exact ⟨hε.2, fun x hxi z hz ↦ h (mem_thickening_iff.mpr
      ⟨A.immersion x, mem_image_of_mem _ (interior_subset hxi), (mem_ball.mp hz).trans hεr.2⟩)⟩
  have heq (i j) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ V i ∩ V j,
      EqOn (p i) (p j) (ball (A.immersion x) ε) := by
    let T := interior {z | p i z = p j z}
    have hT : A.immersion '' (C i ∩ C j) ⊆ T := by
      rintro _ ⟨x, hxi, rfl⟩
      exact mem_interior_iff_mem_nhds.mpr (normalRetraction_eventually_eq A
        (ht i) (ht j) (hp i) (hp j) (hl i) (hl j)
        (fun z hz ↦ ⟨(hn i z hz).1, (hn i z hz).2.1⟩)
        (fun z hz ↦ ⟨(hn j z hz).1, (hn j z hz).2.1⟩)
        (him i) (him j) (hsub i hxi.1) (hsub j hxi.2))
    obtain ⟨r, hr, h⟩ :=
      (((hC i).inter_right (hC j).isClosed).image A.continuous_immersion).exists_thickening_subset_open
        isOpen_interior hT
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
    exact fun x hxi z hz ↦ interior_subset (h (mem_thickening_iff.mpr
      ⟨A.immersion x, mem_image_of_mem _ ⟨interior_subset hxi.1, interior_subset hxi.2⟩,
        (mem_ball.mp hz).trans hε.2⟩))
  have h := (eventually_all_finite s.finite_toSet).mpr fun i _ ↦ (hball i).and
    ((eventually_all_finite s.finite_toSet).mpr fun j _ ↦ heq i j)
  obtain ⟨ε, hε, hε'⟩ := (eventually_mem_nhdsWithin.and h).exists
  let P (x : A.manifold) (z : E) :=
    if h : ∃ i ∈ s, x ∈ V i then p h.choose z else x
  refine ⟨ε, hε, P, s, V, U, p, hs, ?_⟩
  intro i hi
  have hv : V i ⊆ U i := interior_subset.trans (hsub i)
  refine ⟨isOpen_interior, hv, hU i, ?_⟩
  intro x hxi z hz
  have hex : ∃ j ∈ s, x ∈ V j := ⟨i, hi, hxi⟩
  have hP : P x z = p i z := by
    unfold P
    rw [dite_eq_left hex]
    exact (hε' hex.choose hex.choose_spec.1).2 i hi x ⟨hex.choose_spec.2, hxi⟩ hz
  have hzt := (hε' i hi).1.2 x hxi hz
  obtain ⟨hpu, hpn, hmin, hfix⟩ := hn i z hzt
  rw [hP]
  exact ⟨rfl, (hp i).contMDiffAt ((ht i).mem_nhds hzt), hpu, hpn, hmin,
    hfix x (hv hxi) ((mem_ball.mp hz).trans (hε' i hi).1.1)⟩

end LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
