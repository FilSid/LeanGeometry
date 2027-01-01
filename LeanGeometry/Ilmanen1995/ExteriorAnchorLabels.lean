module

public import LeanGeometry.Ilmanen1995.BlowupChartAtlasOverlap
import LeanGeometry.Ilmanen1995.ProjectionTrackDisks
import TauCeti.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.Linarith

/-! # Exterior agreement fixes the labels even inside the replacement disks

Ilmanen (1995), pp. 23–24, (24). A small connected neighborhood of a
prescribed anchor cannot lie in the union of disjoint open disks of still
smaller ambient diameter. Use one exterior point and propagate its label
to the anchor by connectedness inside the chart window.
-/

namespace LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

/-- A prescribed chart at the anchor may differ from the chart furnishing
the exterior comparison. The diameter bound is imposed on the atlas images
of the replacement disks. Only exterior points need a known label. -/
public theorem exists_anchor_label_tolerance
    {q : D.atlas.manifold} {i j : D.atlas.ι} {O : Set D.atlas.manifold}
    (hi : q ∈ range (D.atlas.ιMap i)) (ho : IsOpen O) (hq : q ∈ O)
    (hj : O ⊆ range (D.atlas.ιMap j)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > 0, ∀ᶠ k in atTop,
      ∀ {V : Opens D.atlas.manifold} {U : Opens M} (g : Diffeomorph IP IP V U ∞)
        (hV : D.atlas.immersion ⁻¹' ball (D.atlas.immersion q) ρ ⊆ V),
      (∀ y : V, dist ((S (D.diag k)).position (g y).val) (D.atlas.immersion y.val) < ε) →
      ∀ {ι : Type} (T : ι → Opens D.atlas.manifold),
        Pairwise (Disjoint on fun t ↦ (T t : Set D.atlas.manifold)) →
        (∀ t, ∀ y ∈ T t, ∀ z ∈ T t, dist (D.atlas.immersion y) (D.atlas.immersion z) < ε) →
        (∀ y : V, y.val ∈ O → (∀ t, y.val ∉ T t) → (g y).val ∈ D.compSet j k) →
        (g ⟨q, hV (mem_ball_self hρ)⟩).val ∈ D.compSet i k := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj hq
  have hO := ((D.atlas.ιMap_eq_iff i j a b).mp (ha.trans hb.symm)).2
  rw [← D.atlas.immersion_comp_ιMap, ha] at hO
  obtain ⟨_, r, hr, hsub, hlocal⟩ := (D.O_iff_local_eq i j _).mp hO
  let G := D.atlas.immersion
  let B := O ∩ G ⁻¹' ball (G q) (min ρ (r / 2))
  let L := connectedComponentIn B q
  let := ChartedSpace.locallyConnectedSpace (ℝ × ℝ) D.atlas.manifold
  let := ChartedSpace.perfectSpace (H := ℝ × ℝ) (X := D.atlas.manifold)
  have hL : IsOpen L := (ho.inter (isOpen_ball.preimage D.atlas.continuous_immersion)).connectedComponentIn
  have hqL : q ∈ L := mem_connectedComponentIn ⟨hq, mem_ball_self (lt_min hρ (half_pos hr))⟩
  have hLB : L ⊆ B := connectedComponentIn_subset _ _
  obtain ⟨z, hz, hne⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hL.mem_nhds hqL))
      (self_mem_nhdsWithin : {q}ᶜ ∈ 𝓝[≠] q))
  have hdist : 0 < dist (G z) (G q) := by
    apply dist_pos.mpr
    intro he
    obtain ⟨c, hc⟩ := hj (hLB hz).1
    apply hne
    change z = q
    rw [← hc, ← hb]
    refine (D.atlas.ιMap_eq_iff j j c b).mpr ⟨?_, ((D.atlas.ιMap_eq_iff j j c c).mp rfl).2⟩
    rw [← D.atlas.immersion_comp_ιMap, ← D.atlas.immersion_comp_ιMap, hc, hb]
    exact he
  obtain ⟨_, _, hcomp⟩ := D.eventually_embedded_compSet i
  refine ⟨min (r / 2) (dist (G z) (G q)), lt_min (half_pos hr) hdist, ?_⟩
  filter_upwards [hlocal, hcomp] with k hk hc
  intro V U g hV hd ι T hdisj hdiam hext
  have hLV : L ⊆ V := fun _ hx ↦ hV (ball_subset_ball (min_le_left _ _) (hLB hx).2)
  let f : L → M := fun y ↦ (g ⟨y.val, hLV y.property⟩).val
  have hf : Continuous f :=
    continuous_subtype_val.comp (g.continuous.comp (continuous_subtype_val.subtype_mk _))
  let : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp
    isPreconnected_connectedComponentIn
  have him (y : L) : (S (D.diag k)).position (f y) ∈ ball (G q) r := by
    have h₁ := (lt_min_iff.mp (hd ⟨y.val, hLV y.property⟩)).1
    have h₂ := (lt_min_iff.mp (mem_ball.mp (hLB y.property).2)).2
    exact mem_ball.mpr ((dist_triangle _ (G y.val) _).trans_lt
      ((add_lt_add h₁ h₂).trans_eq (add_halves r)))
  have hmiss : ¬ L ⊆ ⋃ t, (T t : Set D.atlas.manifold) := by
    intro h
    obtain ⟨t, ht⟩ := mem_iUnion.mp (h hqL)
    have hsub' := CollaredRegion.subset_patch_of_preconnected (fun u ↦ (T u).isOpen)
      hdisj isPreconnected_connectedComponentIn h ⟨q, hqL, ht⟩
    exact (lt_min_iff.mp (hdiam t z (hsub' hz) q ht)).2.false
  obtain ⟨y, hy, hout⟩ := not_subset.mp hmiss
  let u : L := ⟨y, hy⟩
  have hu : f u ∈ D.compSet j k := hext ⟨y, hLV hy⟩ (hLB hy).1
    (fun t ht ↦ hout (mem_iUnion.mpr ⟨t, ht⟩))
  have hu' : f u ∈ D.compSet i k ∩ (S (D.diag k)).position ⁻¹' ball (G q) r := by
    rw [hk]
    exact ⟨hu, him u⟩
  have hcov : range f ⊆ (D.compSet i k ∩ (S (D.diag k)).position ⁻¹' D.atlas.U i) ∪
      (D.compSet i k)ᶜ := by
    rintro _ ⟨v, rfl⟩
    by_cases h : f v ∈ D.compSet i k
    · exact Or.inl ⟨h, (hsub (him v)).1⟩
    exact Or.inr h
  have hstay := (isPreconnected_range hf).subset_left_of_subset_union hc.2.1
    hc.1.isOpen_compl (disjoint_compl_right.mono_left inter_subset_left) hcov
    ⟨f u, mem_range_self u, hu'.1, (hsub (him u)).1⟩
  exact (hstay (mem_range_self (⟨q, hqL⟩ : L))).1

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData
