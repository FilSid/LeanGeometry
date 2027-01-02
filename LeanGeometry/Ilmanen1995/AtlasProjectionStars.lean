module

public import LeanGeometry.Ilmanen1995.CompactAtlasProjection
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Tactic.Linarith

/-! # Common nearest-point formulas on stars of labelled patches

Ilmanen (1995), p. 24, (24). Refine the cover *in the limit manifold*,
not in the image of the immersion. The formula assigned to a patch works
on every neighbour, with the original ambient error tolerance. Thus both
assigned formulas agree near the union. The pullback statement requires
material overlap and a common labelling; it does not construct the labels
or identify the original disks of the paper with the refined patches.
-/

namespace LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Filter Metric Set Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E)

/-- `centers` gives a finite subcover. A patch is available at every point
of `K`, even when not selected. `window i` is the original domain of validity
of `formula i` and `sheet i` the larger set of competitors. -/
public structure ProjectionStarCover (K : Set A.manifold) where
  radius : ℝ
  radius_pos : 0 < radius
  project : A.manifold → E → A.manifold
  centers : Finset K
  patch : K → Set A.manifold
  window : K → Set A.manifold
  sheet : K → Set A.manifold
  formula : K → E → A.manifold
  cover : K ⊆ ⋃ i ∈ centers, patch i
  isOpen_patch : ∀ i, IsOpen (patch i)
  center_mem : ∀ i : K, i.val ∈ patch i
  star : ∀ i j, (closure (patch i) ∩ closure (patch j)).Nonempty →
    closure (patch j) ⊆ window i
  isOpen_window : ∀ i, IsOpen (window i)
  window_subset : ∀ i, window i ⊆ sheet i
  isOpen_sheet : ∀ i, IsOpen (sheet i)
  on_window : ∀ i, ∀ x ∈ window i, ∀ z ∈ ball (A.immersion x) radius,
    project x z = formula i z ∧ ContMDiffAt 𝓘(ℝ, E) IP ∞ (formula i) z ∧
    project x z ∈ sheet i ∧
    z - A.immersion (project x z) ∈ TauCeti.normalSubspace IP A.immersion (project x z) ∧
    (∀ w ∈ sheet i, w ≠ project x z →
      dist z (A.immersion (project x z)) < dist z (A.immersion w)) ∧
    (z - A.immersion x ∈ TauCeti.normalSubspace IP A.immersion x → project x z = x)

/-- Refine witnesses of `exists_uniform_nearest_projection` without changing
`P` or `ε`, so that a homotopy using that very `P` needs no change. -/
public theorem exists_projectionStarCover_of_uniform {K : Set A.manifold} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) (P : A.manifold → E → A.manifold) (s : Finset A.manifold)
    (V U : A.manifold → Set A.manifold) (p : A.manifold → E → A.manifold)
    (hcov : K ⊆ ⋃ i ∈ s, V i)
    (h : ∀ i ∈ s, IsOpen (V i) ∧ V i ⊆ U i ∧ IsOpen (U i) ∧
      ∀ x ∈ V i, ∀ z ∈ ball (A.immersion x) ε,
        P x z = p i z ∧ ContMDiffAt 𝓘(ℝ, E) IP ∞ (p i) z ∧ P x z ∈ U i ∧
        z - A.immersion (P x z) ∈ TauCeti.normalSubspace IP A.immersion (P x z) ∧
        (∀ w ∈ U i, w ≠ P x z → dist z (A.immersion (P x z)) < dist z (A.immersion w)) ∧
        (z - A.immersion x ∈ TauCeti.normalSubspace IP A.immersion x → P x z = x)) :
    ∃ C : A.ProjectionStarCover K, C.project = P ∧ C.radius = ε := by
  let : LocallyCompactSpace A.manifold := ChartedSpace.locallyCompactSpace (ℝ × ℝ) A.manifold
  let : MetricSpace A.manifold := TopologicalSpace.metrizableSpaceMetric A.manifold
  have hc : K ⊆ ⋃ i : s, V i.val := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨δ, hδ, hsub⟩ := lebesgue_number_lemma_of_metric hK
    (fun i : s ↦ (h i.val i.property).1) hc
  choose a ha using fun i : K ↦ hsub i.val i.property
  let W (i : K) := ball i.val (δ / 4)
  have hmem (i : K) : i.val ∈ W i := mem_ball_self (by positivity)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩)
  have hstar (i j : K) (hij : (closure (W i) ∩ closure (W j)).Nonempty) :
      closure (W j) ⊆ V (a i).val := by
    obtain ⟨y, hyi, hyj⟩ := hij
    intro x hx
    apply ha i
    apply mem_ball.mpr
    have hd (k : K) (z : A.manifold) (hz : z ∈ closure (W k)) :
        dist z k.val ≤ δ / 4 := mem_closedBall.mp (closure_ball_subset_closedBall hz)
    have hy := hd j y hyj
    rw [dist_comm] at hy
    linarith [hd i y hyi, hd j x hx, dist_triangle x j.val y, dist_triangle x y i.val]
  exact ⟨⟨ε, hε, P, t, W, fun i ↦ V (a i).val, fun i ↦ U (a i).val,
    fun i ↦ p (a i).val, ht, fun _ ↦ isOpen_ball, hmem, hstar,
    fun i ↦ (h _ (a i).property).1, fun i ↦ (h _ (a i).property).2.1,
    fun i ↦ (h _ (a i).property).2.2.1, fun i ↦ (h _ (a i).property).2.2.2⟩, rfl, rfl⟩

/-- A single positive ambient tolerance and finite labelled star cover,
chosen before any material domain or approximating map. -/
public theorem nonempty_projectionStarCover {K : Set A.manifold} (hK : IsCompact K) :
    Nonempty (A.ProjectionStarCover K) := by
  obtain ⟨ε, hε, P, s, V, U, p, hcov, h⟩ := A.exists_uniform_nearest_projection hK
  obtain ⟨C, _, _⟩ := A.exists_projectionStarCover_of_uniform hK hε P s V U p hcov h
  exact ⟨C⟩

namespace ProjectionStarCover

variable {A} {K : Set A.manifold} (C : A.ProjectionStarCover K) {i j : K}

public theorem closure_patch_subset (i : K) : closure (C.patch i) ⊆ C.window i :=
  C.star i i ⟨i.val, subset_closure (C.center_mem i), subset_closure (C.center_mem i)⟩

/-- Support for both formulas includes the entire closed pair, not only the overlap. -/
public theorem union_subset_windows (hij : (closure (C.patch i) ∩ closure (C.patch j)).Nonempty) :
    closure (C.patch i) ∪ closure (C.patch j) ⊆ C.window i ∩ C.window j :=
  subset_inter (union_subset (C.closure_patch_subset i) (C.star i j hij))
    (union_subset (C.star j i (inter_comm _ _ ▸ hij)) (C.closure_patch_subset j))

/-- A formula retracts the immersion on its window. -/
public theorem formula_immersion {x : A.manifold} (hx : x ∈ C.window i) :
    C.formula i (A.immersion x) = x := by
  obtain ⟨he, _, _, _, _, hfix⟩ := C.on_window i x hx _ (mem_ball_self C.radius_pos)
  exact he.symm.trans (hfix (by rw [sub_self]; exact Submodule.zero_mem _))

/-- In particular every closed star is contained in an embedded open set. -/
public theorem isEmbedding_window (i : K) :
    IsEmbedding (fun x : C.window i ↦ A.immersion x.val) := by
  let T := A.immersion '' C.window i
  let g : C.window i → T := fun x ↦ ⟨A.immersion x.val, mem_image_of_mem _ x.property⟩
  have hg : Continuous g := (A.continuous_immersion.comp continuous_subtype_val).subtype_mk _
  have hp : ContinuousOn (C.formula i) T := by
    rintro _ ⟨x, hx, rfl⟩
    exact (C.on_window i x hx _ (mem_ball_self C.radius_pos)).2.1.continuousAt.continuousWithinAt
  have he : T.domRestrict (C.formula i) ∘ g = (Subtype.val : C.window i → A.manifold) :=
    funext fun x ↦ C.formula_immersion x.property
  have hb : IsEmbedding g := IsEmbedding.of_comp hg hp.domRestrict
    (by rw [he]; exact IsEmbedding.subtypeVal)
  exact IsEmbedding.subtypeVal.comp hb

/-- Different labels at a double point really do give different values in the
manifold, even though the two ambient inputs are exactly equal. -/
public theorem formula_ne_of_same_image {x y : A.manifold}
    (hx : x ∈ C.window i) (hy : y ∈ C.window j) (hne : x ≠ y)
    (he : A.immersion x = A.immersion y) :
    C.formula i (A.immersion x) ≠ C.formula j (A.immersion x) := by
  rw [C.formula_immersion hx, he, C.formula_immersion hy]
  exact hne

/-- On the full ambient neighbourhood of the pair, both formulas are smooth
and the common value is strictly nearest even among competitors from either sheet. -/
public theorem nearest_on_pair
    (hij : (closure (C.patch i) ∩ closure (C.patch j)).Nonempty)
    {z : E} (hz : z ∈ thickening C.radius
      (A.immersion '' (closure (C.patch i) ∪ closure (C.patch j)))) :
    C.formula i z = C.formula j z ∧ ContMDiffAt 𝓘(ℝ, E) IP ∞ (C.formula i) z ∧
    ContMDiffAt 𝓘(ℝ, E) IP ∞ (C.formula j) z ∧ C.formula i z ∈ C.sheet i ∩ C.sheet j ∧
    z - A.immersion (C.formula i z) ∈ TauCeti.normalSubspace IP A.immersion (C.formula i z) ∧
    ∀ w ∈ C.sheet i ∪ C.sheet j, w ≠ C.formula i z →
      dist z (A.immersion (C.formula i z)) < dist z (A.immersion w) := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ := mem_thickening_iff.mp hz
  obtain ⟨hi, hj⟩ := C.union_subset_windows hij hx
  obtain ⟨ei, si, mi, hn, li, _⟩ := C.on_window i x hi z (mem_ball.mpr hd)
  obtain ⟨ej, sj, mj, _, lj, _⟩ := C.on_window j x hj z (mem_ball.mpr hd)
  rw [← ei]
  exact ⟨ej, si, sj, ⟨mi, mj⟩, hn, fun w hw ↦ hw.elim (li w) (lj w)⟩

/-- (24) for the refined pair, throughout a uniform ambient neighbourhood of the union. -/
public theorem eqOn_thickening_of_overlap
    (hij : (closure (C.patch i) ∩ closure (C.patch j)).Nonempty) :
    EqOn (C.formula i) (C.formula j) (thickening C.radius
      (A.immersion '' (closure (C.patch i) ∪ closure (C.patch j)))) :=
  fun _ hz ↦ (C.nearest_on_pair hij hz).1

private theorem eqOn_image_of_overlap {M : Type*} {D D' : Set M} {f : M → A.manifold}
    {F : M → E} (hi : MapsTo f D (C.patch i)) (hj : MapsTo f D' (C.patch j))
    (hij : (C.patch i ∩ C.patch j).Nonempty)
    (hclose : ∀ x ∈ D ∪ D', dist (F x) (A.immersion (f x)) < C.radius) :
    EqOn (C.formula i) (C.formula j) (F '' (D ∪ D')) := by
  refine (C.eqOn_thickening_of_overlap
    (hij.mono (inter_subset_inter subset_closure subset_closure))).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  refine mem_thickening_iff.mpr ⟨A.immersion (f y), mem_image_of_mem _ ?_, hclose y hy⟩
  exact hy.imp (fun h ↦ subset_closure (hi h)) (fun h ↦ subset_closure (hj h))

/-- Material overlap produces a common label. Coincidence of ambient images alone
is not a substitute for that hypothesis. No topology on the material domain is needed. -/
public theorem eqOn_of_material_overlap {M : Type*} {D D' : Set M} {f : M → A.manifold}
    {F : M → E} (hi : MapsTo f D (C.patch i)) (hj : MapsTo f D' (C.patch j))
    (hmeet : (D ∩ D').Nonempty)
    (hclose : ∀ x ∈ D ∪ D', dist (F x) (A.immersion (f x)) < C.radius) :
    EqOn (C.formula i) (C.formula j) (F '' (D ∪ D')) := by
  obtain ⟨x, hx, hx'⟩ := hmeet
  exact C.eqOn_image_of_overlap hi hj ⟨f x, hi hx, hj hx'⟩ hclose

/-- The quantifier order in (24) for fixed refined patches. A single late
material intersection suffices, even at indices where the domains no longer meet. -/
public theorem eventually_eqOn_of_frequently_material_overlap
    {M : ℕ → Type*} {D D' : ∀ k, Set (M k)} {f : ∀ k, M k → A.manifold} {F : ∀ k, M k → E}
    (hpatch : ∀ᶠ k in atTop, MapsTo (f k) (D k) (C.patch i) ∧ MapsTo (f k) (D' k) (C.patch j))
    (hmeet : ∃ᶠ k in atTop, (D k ∩ D' k).Nonempty)
    (hclose : ∀ᶠ k in atTop, ∀ x ∈ D k ∪ D' k, dist (F k x) (A.immersion (f k x)) < C.radius) :
    ∀ᶠ k in atTop, EqOn (C.formula i) (C.formula j) (F k '' (D k ∪ D' k)) := by
  obtain ⟨k, ⟨x, hx, hx'⟩, hi, hj⟩ := (hmeet.and_eventually hpatch).exists
  have hij : (C.patch i ∩ C.patch j).Nonempty := ⟨f k x, hi hx, hj hx'⟩
  filter_upwards [hpatch, hclose] with n hn hd
  exact C.eqOn_image_of_overlap hn.1 hn.2 hij hd

end ProjectionStarCover

end LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
