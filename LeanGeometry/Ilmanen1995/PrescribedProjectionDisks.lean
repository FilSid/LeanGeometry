module

public import LeanGeometry.Ilmanen1995.MergedProjection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Including independently prescribed small material sets in the disk merger

Ilmanen (1995), p. 24. A material set meeting the exterior has an anchor at
which the initial projection is fixed. On a connected set the same local
selector can be used at the anchor position throughout the set. This
controls the diameter of the raw projection by the actual material image
diameter with no error proportional to the number of sets.
-/

namespace LeanGeometry.Ilmanen1995.ControlledSheetProjection

open Filter Function Metric Set TopologicalSpace Topology
open scoped Classical ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold}
    {U : Opens M} {V : Opens A.manifold} {X : M → E} {ι : Type}
    {F : A.manifold → E} {H : unitInterval × V → A.manifold}
    {T : ι → Opens A.manifold} {s : ι → ℝ} {b : ι → A.manifold} {L : ℝ}
    (q : ControlledSheetProjection A K)

/-- The image of a connected material set can be charged once to its own
extrinsic diameter, even if the projection folds inside a gluing disk. -/
public theorem dist_project_le_of_connected (g : Diffeomorph IP IP V U ∞)
    (hV : (V : Set A.manifold) ⊆ K)
    (hc : ∀ x : V, dist (X (g x).val) (A.immersion x.val) < q.radius / 2)
    {B : Set M} (hB : IsConnected B) (hu : B ⊆ U) (hb : Bornology.IsBounded (X '' B))
    (hd : diam (X '' B) < q.radius / 2)
    {x y : V} (hx : (g x).val ∈ B) (hy : (g y).val ∈ B) :
    dist (A.immersion (q.P x.val (X (g x).val))) (A.immersion (q.P y.val (X (g y).val))) ≤
      q.L * dist (X (g x).val) (X (g y).val) := by
  let E₀ := (fun z : V ↦ (g z).val) ⁻¹' B
  have hE : IsConnected E₀ :=
    hB.preimage_of_isOpenMap (Subtype.val_injective.comp g.injective)
      (U.isOpen.isOpenMap_subtype_val.comp g.toHomeomorph.isOpenMap)
      (fun w hw ↦ ⟨g.symm ⟨w, hu hw⟩, congrArg Subtype.val (g.apply_symm_apply _)⟩)
  have hball (z : V) (hz : z ∈ E₀) :
      X (g y).val ∈ ball (A.immersion z.val) q.radius := by
    apply mem_ball.mpr
    have h := (dist_le_diam_of_mem hb (mem_image_of_mem X hy)
      (mem_image_of_mem X (show (g z).val ∈ B from hz))).trans_lt hd
    exact (dist_triangle _ (X (g z).val) _).trans_lt
      ((add_lt_add h (hc z)).trans_eq (add_halves _))
  have he := q.eq_on_disk (hE.isPreconnected.image Subtype.val continuous_subtype_val.continuousOn)
    (fun _ ⟨z, _, hz⟩ ↦ hz ▸ hV z.property)
    (z := X (g y).val) (by rintro _ ⟨z, hz, rfl⟩; exact hball z hz)
    (mem_image_of_mem _ (show x ∈ E₀ from hx)) (mem_image_of_mem _ (show y ∈ E₀ from hy))
  rw [← he]
  exact q.lip _ (hV x.property) _ (mem_ball.mpr ((hc x).trans (half_lt_self q.pos))) _
    (hball x hx)

private theorem exists_exterior_charge (g : Diffeomorph IP IP V U ∞)
    (hV : (V : Set A.manifold) ⊆ K)
    (hc : ∀ x : V, dist (X (g x).val) (A.immersion x.val) < q.radius / 2)
    (hp : IsCoveredProjection A F V T s b L H)
    (hz : ∀ x : V, H (0, x) = q.P x.val (X (g x).val))
    {B : Set M} (hB : IsConnected B) (hu : B ⊆ U) (hb : Bornology.IsBounded (X '' B))
    {r : ℝ} (hr : diam (X '' B) < r) (hd : r < q.radius / 2) :
    ∃ z ∈ K, ∃ W : Set A.manifold, IsPreconnected W ∧ z ∈ W ∧
      W ⊆ A.immersion ⁻¹' ball (A.immersion z) (q.L * r) ∧
      ∀ x : V, (g x).val ∈ B → (∀ i, x.val ∉ T i) → x.val ∈ W := by
  let E₀ := (fun z : V ↦ (g z).val) ⁻¹' B
  have hE : IsConnected E₀ :=
    hB.preimage_of_isOpenMap (Subtype.val_injective.comp g.injective)
      (U.isOpen.isOpenMap_subtype_val.comp g.toHomeomorph.isOpenMap)
      (fun w hw ↦ ⟨g.symm ⟨w, hu hw⟩, congrArg Subtype.val (g.apply_symm_apply _)⟩)
  by_cases h : ∃ y ∈ E₀, ∀ i, y.val ∉ T i
  · obtain ⟨y, hy, hy'⟩ := h
    have he := hp.fixed y hy' 0
    refine ⟨y.val, hV y.property, (fun x ↦ H (0, x)) '' E₀,
      hE.isPreconnected.image _ (hp.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn,
      ⟨y, hy, he⟩, ?_, fun x hx hx' ↦ ⟨x, hx, hp.fixed x hx' 0⟩⟩
    rintro _ ⟨x, hx, rfl⟩
    change dist (A.immersion (H (0, x))) (A.immersion y.val) < _
    rw [← he, hz, hz]
    apply (q.dist_project_le_of_connected g hV hc hB hu hb (hr.trans hd) hx hy).trans_lt
    exact mul_lt_mul_of_pos_left ((dist_le_diam_of_mem hb (mem_image_of_mem X hx)
      (mem_image_of_mem X hy)).trans_lt hr) q.Lpos
  obtain ⟨y, hy⟩ := hE.nonempty
  refine ⟨y.val, hV y.property, {y.val}, isPreconnected_singleton, rfl, ?_,
    fun x hx hx' ↦ (h ⟨x, hx, hx'⟩).elim⟩
  exact singleton_subset_iff.mpr (mem_ball_self (mul_pos q.Lpos (diam_nonneg.trans_lt hr)))

/-- Merge the complete tracks of the gluing disks together with any
finite collection of connected material sets. The collection can depend
on the approximation and need not be disjoint. -/
public theorem exists_prescribed_merge_tolerance (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ {V : Opens A.manifold} {F : A.manifold → E} {ι : Type} [Fintype ι]
        {T : ι → Opens A.manifold} {s : ι → ℝ} {b : ι → A.manifold} {L : ℝ}
        {H : unitInterval × V → A.manifold} {U : Opens M} {X : M → E}
        (g : Diffeomorph IP IP V U ∞),
      (V : Set A.manifold) ⊆ K →
      (∀ x : V, dist (X (g x).val) (A.immersion x.val) < q.radius / 2) →
      (∑ i, L * s i) < δ → IsCoveredProjection A F V T s b L H →
      (∀ x : V, H (0, x) = q.P x.val (X (g x).val)) →
      ∀ {γ : Type} [Fintype γ] (B : γ → Set M),
        (∀ i, IsConnected (B i) ∧ B i ⊆ U ∧ Bornology.IsBounded (X '' B i)) →
        (∑ i, diam (X '' B i)) < δ →
      ∃ (α : Type) (_ : Fintype α) (P : α → Opens A.manifold) (d : α → ℝ) (τ : ι → α),
        HasMergedProjectionDisks A V T H P d τ η ∧
        ∀ i, ∃ j, ∀ x : V, (g x).val ∈ B i → x.val ∈ P j := by
  obtain ⟨a, ha, hm⟩ := A.exists_short_disk_cover_of_connected hK hη
  let δ := min (q.radius / 2) (a / (1 + q.L))
  have hL := q.Lpos
  have hδ : 0 < δ := lt_min (half_pos q.pos) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro V F ι _ T s b L H U X g hV hc hsum hp hz γ _ B hB hdiam
  have he : ∀ᶠ u in 𝓝[>] (0 : ℝ), (∑ i, (diam (X '' B i) + u)) < δ := by
    have ht : Continuous (fun u : ℝ ↦ ∑ i, (diam (X '' B i) + u)) :=
      continuous_finsetSum _ fun _ _ ↦ continuous_const.add continuous_id
    exact ht.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hdiam))
  obtain ⟨u, hu, htot⟩ := ((show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin).and he).exists
  let r (i) := diam (X '' B i) + u
  have hr (i) : 0 < r i := add_pos_of_nonneg_of_pos diam_nonneg hu
  have hd (i) : r i < q.radius / 2 :=
    ((Finset.single_le_sum (fun j _ ↦ (hr j).le) (Finset.mem_univ i)).trans_lt htot).trans_le
      (min_le_left _ _)
  choose v hv Z hZ using fun i ↦ q.exists_exterior_charge g hV hc hp hz
    (hB i).1 (hB i).2.1 (hB i).2.2 (lt_add_of_pos_right _ hu) (hd i)
  obtain ⟨W, hw, hin, _⟩ := hp.exists_enlargement
  have hb (i) : b i ∈ W i := (hw i).2.2.1 (hp.anchor i)
  have hpos (i) : 0 < L * s i := by
    simpa only [mem_preimage, mem_ball, dist_self] using (hw i).2.2.2 (hb i)
  have hbudget : (∑ i, Sum.elim (fun i ↦ L * s i) (fun i ↦ q.L * r i) i) < a := by
    rw [Fintype.sum_sum_type]
    change (∑ i, L * s i) + (∑ i, q.L * r i) < a
    rw [← Finset.mul_sum _ _ q.L]
    have hδa := (le_div_iff₀ (by positivity : 0 < 1 + q.L)).mp
      (show δ ≤ a / (1 + q.L) from min_le_right ..)
    exact (add_lt_add hsum (mul_lt_mul_of_pos_left htot hL)).trans_le (show δ + q.L * δ ≤ a by linarith only [hδa])
  obtain ⟨α, _, P, e, d, hcov, hass⟩ := hm (ι ⊕ γ) (Sum.elim b v) _ (Sum.elim W Z)
    (Sum.rec (fun i ↦ hV (hp.sub i (hp.anchor i))) hv)
    (Sum.rec hpos (fun i ↦ mul_pos hL (hr i))) hbudget
    (Sum.rec (fun i ↦ ⟨(hw i).2.1, hb i, (hw i).2.2.2⟩)
      (fun i ↦ ⟨(hZ i).1, (hZ i).2.1, (hZ i).2.2.1⟩))
  choose τ hτ using fun i ↦ (hass (.inl i)).exists
  refine ⟨α, inferInstance, P, d, τ,
    ⟨⟨_, e, hcov, ?_⟩, fun i ↦ (hw i).2.2.1.trans (hτ i), fun i x hx t ↦ hτ i (hin i x hx t)⟩, ?_⟩
  · intro x t ht
    by_cases hx : ∃ i, x.val ∈ T i
    · obtain ⟨i, hi⟩ := hx
      exact ⟨mem_iUnion.mpr ⟨.inl i, (hw i).2.2.1 hi⟩, mem_iUnion.mpr ⟨.inl i, hin i x hi t⟩⟩
    exact (ht (hp.fixed x (not_exists.mp hx) t)).elim
  intro i
  let E₀ := (fun z : V ↦ (g z).val) ⁻¹' B i
  have hE : IsConnected E₀ :=
    (hB i).1.preimage_of_isOpenMap (Subtype.val_injective.comp g.injective)
      (U.isOpen.isOpenMap_subtype_val.comp g.toHomeomorph.isOpenMap)
      (fun w hw ↦ ⟨g.symm ⟨w, (hB i).2.1 hw⟩, congrArg Subtype.val (g.apply_symm_apply _)⟩)
  have hsub : Subtype.val '' E₀ ⊆ ⋃ j, (P j : Set A.manifold) := by
    rintro _ ⟨x, hx, rfl⟩
    apply hcov.cover
    by_cases hx' : ∃ k, x.val ∈ T k
    · obtain ⟨k, hk⟩ := hx'
      exact mem_iUnion.mpr ⟨.inl k, (hw k).2.2.1 hk⟩
    exact mem_iUnion.mpr ⟨.inr i, (hZ i).2.2.2 x hx (not_exists.mp hx')⟩
  obtain ⟨x, hx⟩ := hE.nonempty
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hsub (mem_image_of_mem _ hx))
  refine ⟨j, fun y hy ↦ CollaredRegion.subset_patch_of_preconnected (fun j ↦ (P j).isOpen)
    hcov.disjoint (hE.isPreconnected.image _ continuous_subtype_val.continuousOn) hsub
    ⟨x.val, mem_image_of_mem _ hx, hj⟩ (mem_image_of_mem _ hy)⟩

end LeanGeometry.Ilmanen1995.ControlledSheetProjection
