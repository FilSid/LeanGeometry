module

public import LeanGeometry.Ilmanen1995.RegularZeroGraph
import all LeanGeometry.Ilmanen1995.SmoothLevelGraph
import all LeanGeometry.Ilmanen1995.MovingLevelComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Small supported adjustments on a compact collar

For the additional deformation on p. 25 of Ilmanen (1995), measure displacement
in the target of a fixed map (in the projection application, the atlas immersion).
Control the whole track so reversing a diffeomorphism
costs no loss of tolerance. Compactness is needed only on the closed collar.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff Manifold

variable {N Y : Type*} [TopologicalSpace N] [PseudoMetricSpace Y]
    {f g : N → N} {F : N → Y} {S T : Set N} {ε η : ℝ}

/-- A supported homotopy with every pair of points on each mapped track
at distance strictly less than `ε`. -/
@[expose] public def HasSmallSupportedHomotopy (f : N → N) (S : Set N) (F : N → Y)
    (ε : ℝ) : Prop :=
  ∃ H : unitInterval × N → N, Continuous H ∧ (∀ x, H (0, x) = x) ∧
    (∀ x, H (1, x) = f x) ∧ (∀ t, ∀ x ∉ S, H (t, x) = x) ∧
    (∀ t, ∀ x ∈ S, H (t, x) ∈ S) ∧
    ∀ s t x, dist (F (H (s, x))) (F (H (t, x))) < ε

namespace HasSmallSupportedHomotopy

public theorem supported (h : HasSmallSupportedHomotopy f S F ε) : HasSupportedHomotopy f S := by
  obtain ⟨H, hc, h0, h1, ho, hm, _⟩ := h
  exact ⟨H, hc, h0, h1, ho, hm⟩

/-- The uniform estimate relative to the starting point, on the same homotopy. -/
public theorem exists_dist_lt (h : HasSmallSupportedHomotopy f S F ε) :
    ∃ H : unitInterval × N → N, Continuous H ∧ (∀ x, H (0, x) = x) ∧
      (∀ x, H (1, x) = f x) ∧ (∀ t, ∀ x ∉ S, H (t, x) = x) ∧
      (∀ t, ∀ x ∈ S, H (t, x) ∈ S) ∧ ∀ t x, dist (F (H (t, x))) (F x) < ε := by
  obtain ⟨H, hc, h0, h1, ho, hm, hd⟩ := h
  refine ⟨H, hc, h0, h1, ho, hm, fun t x ↦ ?_⟩
  simpa only [h0] using hd t 0 x

public theorem id (S : Set N) (F : N → Y) (hε : 0 < ε) :
    HasSmallSupportedHomotopy _root_.id S F ε :=
  ⟨Prod.snd, continuous_snd, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ hx ↦ hx,
    fun _ _ _ ↦ (dist_self _).trans_lt hε⟩

public theorem mono (h : HasSmallSupportedHomotopy f S F ε) (hst : S ⊆ T) :
    HasSmallSupportedHomotopy f T F ε := by
  obtain ⟨H, hc, h0, h1, ho, hm, hd⟩ := h
  refine ⟨H, hc, h0, h1, fun t x hx ↦ ho t x (mt (@hst x) hx), ?_, hd⟩
  intro t x hx
  by_cases hs : x ∈ S
  · exact hst (hm t x hs)
  rwa [ho _ _ hs]

/-- Run the first deformation to completion and then the second one. The
intermediate point on each trajectory is fixed when measuring the two costs. -/
public theorem comp (hg : HasSmallSupportedHomotopy g S F η)
    (hf : HasSmallSupportedHomotopy f S F ε) :
    HasSmallSupportedHomotopy (g ∘ f) S F (ε + η) := by
  obtain ⟨H, hc, h0, h1, ho, hm, hd⟩ := hf
  obtain ⟨K, kc, k0, k1, ko, km, kd⟩ := hg
  have cf : Continuous f := (hc.comp (continuous_const.prodMk continuous_id)).congr h1
  have cg : Continuous g := (kc.comp (continuous_const.prodMk continuous_id)).congr k1
  let A : ContinuousMap.Homotopy (ContinuousMap.id N) ⟨f, cf⟩ := ⟨⟨H, hc⟩, h0, h1⟩
  let B : ContinuousMap.Homotopy ⟨f, cf⟩ ⟨g ∘ f, cg.comp cf⟩ :=
    ⟨⟨fun p ↦ K (p.1, f p.2), kc.comp (continuous_fst.prodMk (cf.comp continuous_snd))⟩,
      fun x ↦ k0 _, fun x ↦ k1 _⟩
  let L := A.trans B
  have hor (s x) : (∃ t, L (s, x) = H (t, x)) ∨ (∃ t, L (s, x) = K (t, f x)) := by
    unfold L
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  refine ⟨L, L.continuous, L.map_zero_left, L.map_one_left, ?_, ?_, ?_⟩
  · intro t x hx
    rcases hor t x with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact hu.trans (ho u _ hx)
    rw [hu, ← h1, ho _ _ hx, ko _ _ hx]
  · intro t x hx
    rcases hor t x with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rw [hu]
    · exact hm _ _ hx
    rw [← h1]
    exact km _ _ (hm _ _ hx)
  · intro s t x
    have cross (u v) : dist (F (H (u, x))) (F (K (v, f x))) < ε + η := by
      have h := hd u 1 x
      have k := kd 0 v (f x)
      rw [h1] at h
      rw [k0] at k
      exact (dist_triangle _ (F (f x)) _).trans_lt (add_lt_add h k)
    rcases hor s x with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
      rcases hor t x with ⟨v, hv⟩ | ⟨v, hv⟩ <;> rw [hu, hv]
    · exact (hd u v x).trans (lt_add_of_pos_right _ (dist_nonneg.trans_lt (kd 0 0 x)))
    · exact cross u v
    · rw [dist_comm]; exact cross v u
    · exact (kd u v _).trans (lt_add_of_pos_left _ (dist_nonneg.trans_lt (hd 0 0 x)))

public theorem symm {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace B] [ChartedSpace B N] {I : ModelWithCorners ℝ E B}
    {e : Diffeomorph I I N N ∞} (he : HasSmallSupportedHomotopy e S F ε) :
    HasSmallSupportedHomotopy e.symm S F ε := by
  obtain ⟨H, hc, h0, h1, ho, hm, hd⟩ := he
  have hfix (x) (hx : x ∉ S) : e.symm x = x :=
    (congrArg e.symm ((h1 x).symm.trans (ho 1 x hx))).symm.trans (e.symm_apply_apply x)
  refine ⟨fun p ↦ H (unitInterval.symm p.1, e.symm p.2),
    hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (e.symm.continuous.comp continuous_snd)), ?_, ?_, ?_, ?_, fun _ _ _ ↦ hd _ _ _⟩
  · intro x
    simp only [unitInterval.symm_zero, h1, e.apply_symm_apply]
  · intro x
    simp only [unitInterval.symm_one, h0]
  · intro t x hx
    simp only [hfix x hx, ho _ _ hx]
  · intro t x hx
    apply hm
    by_contra hn
    have h := (h1 _).symm.trans (ho 1 _ hn)
    rw [e.apply_symm_apply] at h
    exact hn (h ▸ hx)

/-- For gluing disjoint bands each
point follows at most one of the two tracks. -/
public theorem comp_disjoint (hg : HasSmallSupportedHomotopy g T F ε)
    (hf : HasSmallSupportedHomotopy f S F ε) (hst : Disjoint S T) :
    HasSmallSupportedHomotopy (g ∘ f) (S ∪ T) F ε := by
  obtain ⟨H, hc, h0, h1, ho, hm, hd⟩ := hf
  obtain ⟨K, kc, k0, k1, ko, km, kd⟩ := hg
  refine ⟨fun p ↦ K (p.1, H p), kc.comp (continuous_fst.prodMk hc), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [h0, k0]
  · intro x
    simp only [h1, k1, comp_apply]
  · intro t x hx
    simp only [ho _ x (fun h ↦ hx (Or.inl h)), ko _ x (fun h ↦ hx (Or.inr h))]
  · intro t x hx
    dsimp only
    rcases hx with hs | ht
    · rw [ko _ _ (disjoint_left.mp hst (hm t x hs))]
      exact Or.inl (hm t x hs)
    rw [ho _ _ (disjoint_left.mp hst.symm ht)]
    exact Or.inr (km t x ht)
  · intro s t x
    dsimp only
    by_cases hx : x ∈ S
    · rw [ko _ _ (disjoint_left.mp hst (hm s x hx)), ko _ _ (disjoint_left.mp hst (hm t x hx))]
      exact hd s t x
    rw [ho _ _ hx, ho _ _ hx]
    exact kd s t x

end HasSmallSupportedHomotopy

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {a b : ℝ}

/-- Uniform continuity in height on a compact strip, with no metric on the base.
The maximum of height separation and remaining tolerance is strictly positive
even on the diagonal, so has a positive uniform lower bound. -/
public theorem exists_vertical_dist_tolerance {G : M × ℝ → Y}
    (hc : ContinuousOn G (univ ×ˢ Icc a b)) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |s - t| < δ →
      dist (G (x, s)) (G (x, t)) < ε := by
  let K : Set (M × ℝ × ℝ) := univ ×ˢ (Icc a b ×ˢ Icc a b)
  have hK : IsCompact K := isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have h₁ : ContinuousOn (fun p ↦ G (p.1, p.2.1)) K :=
    hc.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  have h₂ : ContinuousOn (fun p ↦ G (p.1, p.2.2)) K :=
    hc.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn fun _ hp ↦ ⟨hp.1, hp.2.2⟩
  have h : ContinuousOn (fun p ↦ max |p.2.1 - p.2.2|
      (ε - dist (G (p.1, p.2.1)) (G (p.1, p.2.2)))) K :=
    (continuous_snd.fst.sub continuous_snd.snd).abs.continuousOn.sup
      (continuousOn_const.sub (continuous_dist.comp_continuousOn (h₁.prodMk h₂)))
  have hp (p : M × ℝ × ℝ) (_ : p ∈ K) : 0 < max |p.2.1 - p.2.2|
      (ε - dist (G (p.1, p.2.1)) (G (p.1, p.2.2))) := by
    by_cases he : p.2.1 = p.2.2
    · exact lt_max_of_lt_right (by rw [he, dist_self, sub_zero]; exact hε)
    exact lt_max_of_lt_left (abs_pos.mpr (sub_ne_zero.mpr he))
  obtain ⟨δ, hδ, hbound⟩ := hK.exists_forall_le' h hp
  refine ⟨δ, hδ, fun x s hs t ht hst ↦ ?_⟩
  exact sub_pos.mp (hδ.trans_le ((le_max_iff.mp
    (hbound (x, s, t) ⟨mem_univ _, hs, ht⟩)).resolve_left hst.not_ge))

variable [T2Space N]

/-- The tolerance depends on the fixed compact collar and observation map but
not on the vertical map. The supported deformation is straight interpolation
in height. The endpoint displacement controls the separation of any two times. -/
public theorem exists_small_vertical_interpolation
    (C : OpenPartialHomeomorph (M × ℝ) N) (hsub : univ ×ˢ Icc a b ⊆ C.source)
    (hF : ContinuousOn F (C '' (univ ×ˢ Icc a b))) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {e : M × ℝ → M × ℝ}, Continuous e → Injective e →
      (∀ x t, (e (x, t)).1 = x) → (∀ z ∉ univ ×ˢ Icc a b, e z = z) →
      (∀ z ∈ univ ×ˢ Icc a b, |(e z).2 - z.2| < δ) → ∀ {Φ : N → N},
      (∀ x ∈ C.source, Φ (C x) = C (e x)) →
      (∀ y ∉ C '' (univ ×ˢ Icc a b), Φ y = y) →
      ∃ H : unitInterval × N → N, Continuous H ∧ (∀ x, H (0, x) = x) ∧
        (∀ x, H (1, x) = Φ x) ∧ (∀ t, ∀ x ∉ C '' (univ ×ˢ Icc a b), H (t, x) = x) ∧
        (∀ t, ∀ x ∈ C '' (univ ×ˢ Icc a b), H (t, x) ∈ C '' (univ ×ˢ Icc a b)) ∧
        (∀ s t x, dist (F (H (s, x))) (F (H (t, x))) < ε) ∧
        ∀ t, ∀ z ∈ C.source,
          H (t, C z) = C (z.1, (1 - (t : ℝ)) * z.2 + (t : ℝ) * (e z).2) := by
  classical
  let K : Set (M × ℝ) := univ ×ˢ Icc a b
  have hFC : ContinuousOn (F ∘ C) K :=
    hF.comp (C.continuousOn.mono hsub) (mapsTo_image C K)
  obtain ⟨δ, hδ, hd⟩ := exists_vertical_dist_tolerance hFC hε
  refine ⟨δ, hδ, ?_⟩
  intro e hc hi hfst he hsmall Φ hΦ hfix
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hclosed : IsClosed (C '' K) :=
    (hK.image_of_continuousOn (C.continuousOn.mono hsub)).isClosed
  have hmaps : MapsTo e K K := by
    intro z hz
    by_contra hn
    exact hn ((hi (he _ hn)).symm ▸ hz)
  let L (t : unitInterval) (z : M × ℝ) : M × ℝ :=
    (z.1, (1 - (t : ℝ)) * z.2 + (t : ℝ) * (e z).2)
  have hL (t) (z) (hz : z ∈ K) : L t z ∈ K := by
    exact ⟨mem_univ _, convex_Icc a b hz.2 (hmaps hz).2
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)⟩
  have hdist (s t : unitInterval) (z) (hz : z ∈ K) : |(L s z).2 - (L t z).2| < δ := by
    have hst : |(s : ℝ) - t| ≤ 1 := abs_le.mpr
      ⟨by linarith only [s.2.1, t.2.2], by linarith only [s.2.2, t.2.1]⟩
    rw [show (L s z).2 - (L t z).2 = ((s : ℝ) - t) * ((e z).2 - z.2) by dsimp [L]; ring,
      abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hst).trans_lt (hsmall z hz)
  have houtside (t) (z) (hz : z ∉ K) : L t z = z := by
    simp only [L, he z hz, sub_mul, one_mul, sub_add_cancel, Prod.mk.eta]
  have hsource (t) (z) (hz : z ∈ C.source) : L t z ∈ C.source := by
    by_cases hk : z ∈ K
    · exact hsub (hL t z hk)
    rwa [houtside t z hk]
  let H (p : unitInterval × N) := if p.2 ∈ C.target then C (L p.1 (C.symm p.2)) else p.2
  have hout (t : unitInterval) (x : N) (hx : x ∉ C '' K) : H (t, x) = x := by
    by_cases ht : x ∈ C.target
    · have hh : C.symm x ∉ K := fun h ↦ hx ⟨_, h, C.right_inv ht⟩
      simp only [H, ite_eq_left ht, houtside t _ hh, C.right_inv ht]
    simp only [H, ite_eq_right ht]
  have hin (t : unitInterval) (z) (hz : z ∈ C.source) : H (t, C z) = C (L t z) := by
    simp only [H, ite_eq_left (C.map_source hz), C.left_inv hz]
  refine ⟨H, ?_, ?_, ?_, hout, ?_, ?_, hin⟩
  · refine continuous_iff_continuousAt.mpr ?_
    rintro ⟨t, y⟩
    by_cases hy : y ∈ C.target
    · have hsym : ContinuousAt (fun p : unitInterval × N ↦ C.symm p.2) (t, y) :=
        (C.continuousOn_symm.continuousAt (C.open_target.mem_nhds hy)).comp
          continuous_snd.continuousAt
      have ht : ContinuousAt (fun p : unitInterval × N ↦ (p.1 : ℝ)) (t, y) :=
        (continuous_subtype_val.comp continuous_fst).continuousAt
      have hcont : ContinuousAt (fun p : unitInterval × N ↦ L p.1 (C.symm p.2)) (t, y) :=
        hsym.fst.prodMk (((continuousAt_const.sub ht).mul hsym.snd).add
          (ht.mul (hc.continuousAt.comp hsym).snd))
      apply ((C.continuousOn.continuousAt (C.open_source.mem_nhds
        (hsource t _ (C.map_target hy)))).comp_of_eq hcont rfl).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.eventually (C.open_target.eventually_mem hy)]
        with p hp
      exact ite_eq_left hp
    have hnot : y ∉ C '' K := fun h ↦ hy (C.mapsTo.image_subset (image_mono hsub h))
    apply continuous_snd.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (hclosed.isOpen_compl.eventually_mem hnot)]
      with p hp using hout p.1 p.2 hp
  · intro y
    by_cases hy : y ∈ C '' K
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [hin _ _ (hsub hz)]
      simp [L]
    exact hout 0 y hy
  · intro y
    by_cases hy : y ∈ C '' K
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [hin _ _ (hsub hz), hΦ _ (hsub hz)]
      have h : L 1 z = e z := Prod.ext (hfst z.1 z.2).symm (by simp [L])
      rw [h]
    exact (hout 1 y hy).trans (hfix y hy).symm
  · rintro t _ ⟨z, hz, rfl⟩
    rw [hin _ _ (hsub hz)]
    exact mem_image_of_mem _ (hL _ _ hz)
  · intro s t y
    by_cases hy : y ∈ C '' K
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [hin _ _ (hsub hz), hin _ _ (hsub hz)]
      exact hd z.1 _ (hL s z hz).2 _ (hL t z hz).2 (hdist s t z hz)
    rw [hout _ _ hy, hout _ _ hy, dist_self]
    exact hε

/-- Package the straight interpolation for composition and inversion. -/
public theorem HasSmallSupportedHomotopy.exists_of_vertical
    (C : OpenPartialHomeomorph (M × ℝ) N) (hsub : univ ×ˢ Icc a b ⊆ C.source)
    (hF : ContinuousOn F (C '' (univ ×ˢ Icc a b))) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {e : M × ℝ → M × ℝ}, Continuous e → Injective e →
      (∀ x t, (e (x, t)).1 = x) → (∀ z ∉ univ ×ˢ Icc a b, e z = z) →
      (∀ z ∈ univ ×ˢ Icc a b, |(e z).2 - z.2| < δ) → ∀ {Φ : N → N},
      (∀ x ∈ C.source, Φ (C x) = C (e x)) →
      (∀ y ∉ C '' (univ ×ˢ Icc a b), Φ y = y) →
      HasSmallSupportedHomotopy Φ (C '' (univ ×ˢ Icc a b)) F ε := by
  obtain ⟨δ, hδ, h⟩ := exists_small_vertical_interpolation C hsub hF hε
  refine ⟨δ, hδ, ?_⟩
  intro e hc hi hfst he hsmall Φ hΦ hfix
  obtain ⟨H, hH, h0, h1, ho, hm, hd, _⟩ := h hc hi hfst he hsmall hΦ hfix
  exact ⟨H, hH, h0, h1, ho, hm, hd⟩

variable {P B Q D : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [TopologicalSpace B] [ChartedSpace B M] {I : ModelWithCorners ℝ P B}
    [IsManifold I ∞ M] [BoundarylessManifold I M]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [TopologicalSpace D] [ChartedSpace D N]
    {J : ModelWithCorners ℝ Q D} {w : ℝ}

/-- Quantitative form of `exists_supported_adjustment_of_deriv_pos_at_zero`.
Choose a thinner cutoff before choosing the graph. The adjustment preserves
this thinner strip, hence moves every height by less than the vertical tolerance,
without needing any derivative bounds on the graph. -/
public theorem exists_small_supported_adjustment_of_deriv_pos_at_zero
    (C : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (M × ℝ) N ∞) (hw : 0 < w)
    (hsource : univ ×ˢ Ioo (-w) w ⊆ C.source) {p : N → ℝ}
    (hp : ∀ x, ∀ t ∈ Ioo (-w) w, p (C (x, t)) = t)
    (hF : ContinuousOn F (C '' (univ ×ˢ Icc (-(w / 2)) (w / 2)))) (hε : 0 < ε) :
    ∃ a > 0, a < w ∧ ∀ g : N → ℝ,
      (∀ x, ∀ t ∈ Ioo (-w) w, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (g ∘ C) (x, t)) →
      (∀ x, ∀ t ∈ Ioo (-w) w, g (C (x, t)) = 0 → 0 < deriv (fun s ↦ g (C (x, s))) t) →
      (∀ x, g (C (x, -a)) < 0 ∧ 0 < g (C (x, a))) →
      (∀ y ∉ C '' (univ ×ˢ Ioo (-w) w), g y < 0 ↔ p y < 0) →
      ∃ Φ : Diffeomorph J J N N ∞,
        HasSmallSupportedHomotopy Φ (C '' (univ ×ˢ Icc (-(w / 2)) (w / 2))) F ε ∧
        (∀ y ∉ C '' (univ ×ˢ Icc (-(w / 2)) (w / 2)), Φ y = y ∧ Φ.symm y = y) ∧
        (∀ x, g (Φ (C (x, 0))) = 0) ∧
        (∀ y, g (Φ y) < 0 ↔ p y < 0) ∧ (∀ y, p (Φ.symm y) < 0 ↔ g y < 0) := by
  let K : Set (M × ℝ) := univ ×ˢ Icc (-(w / 2)) (w / 2)
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hsub : K ⊆ univ ×ˢ Ioo (-w) w :=
    prod_mono subset_rfl (Icc_subset_Ioo (neg_lt_neg (half_lt_self hw)) (half_lt_self hw))
  obtain ⟨δ, hδ, hv⟩ := HasSmallSupportedHomotopy.exists_of_vertical
    C.toOpenPartialHomeomorph (hsub.trans hsource) hF hε
  let c := min (w / 2) (δ / 2)
  have hc : 0 < c := lt_min (half_pos hw) (half_pos hδ)
  have hcw : c ≤ w / 2 := min_le_left _ _
  obtain ⟨σ, hσ, hadj⟩ := exists_smoothCollarAdjustment (M := M) I hc
  have ha := lt_min hσ (half_pos hw)
  have haw := (min_le_right σ (w / 2)).trans_lt (half_lt_self hw)
  refine ⟨_, ha, haw, ?_⟩
  intro g hg hd hends hout
  obtain ⟨u, hu, hsmall, hz, hlevel⟩ :=
    exists_smoothLevelGraph_of_deriv_pos_at_zero ha haw hg hd hends
  obtain ⟨e, hfst, hm, hmid, hfix, hsign, _⟩ :=
    hadj u hu (fun x ↦ (lt_min_iff.mp (hsmall x)).1)
  have he (z : M × ℝ) (hz : z ∉ K) : e z = z :=
    (hfix z.1 z.2 (hcw.trans (le_of_not_gt fun h ↦ hz ⟨mem_univ _, abs_le.mp h.le⟩))).1
  have hdisp (z : M × ℝ) (_ : z ∈ K) : |(e z).2 - z.2| < δ := by
    by_cases h : c ≤ |z.2|
    · rw [show e z = z from (hfix _ _ h).1, sub_self, abs_zero]
      exact hδ
    have h' : |(e z).2| < c := by
      by_contra! hn
      have hzz := e.injective (show e (e z) = e z from (hfix _ _ hn).1)
      exact h (hzz ▸ hn)
    exact (abs_sub _ _).trans_lt (by linarith only [h', not_le.mp h,
      show c ≤ δ / 2 from min_le_right _ _])
  obtain ⟨Φ, hΦ, ho⟩ := extend_in_chart C e hK (hsub.trans hsource) he
  have hhom : HasSmallSupportedHomotopy Φ (C '' K) F ε :=
    hv e.continuous e.injective hfst he hdisp hΦ ho
  have hmatch (y : N) : g (Φ y) < 0 ↔ p y < 0 := by
    by_cases hy : y ∈ C '' (univ ×ˢ Ioo (-w) w)
    · obtain ⟨⟨x, t⟩, ht, rfl⟩ := hy
      rw [hΦ _ (hsource ht), hp x t ht.2]
      have hb := (hcw.trans (half_lt_self hw).le).trans (le_abs_self w)
      have hl := hm x ht.2.1
      have hr := hm x ht.2.2
      dsimp only at hl hr
      rw [(hfix x (-w) (by rw [abs_neg]; exact hb)).1] at hl
      rw [(hfix x w hb).1] at hr
      rw [show e (x, t) = (x, (e (x, t)).2) from Prod.ext (hfst _ _) rfl]
      exact (hlevel x _ ⟨hl, hr⟩).trans (hsign x t)
    rw [ho y (fun h ↦ hy (image_mono hsub h))]
    exact hout y hy
  refine ⟨Φ, hhom, ?_, ?_, hmatch, ?_⟩
  · intro y hy
    exact ⟨ho y hy, (congrArg Φ.symm (ho y hy)).symm.trans (Φ.symm_apply_apply _)⟩
  · intro x
    rw [hΦ _ (hsource ⟨mem_univ _, neg_lt_zero.mpr hw, hw⟩),
      hmid x 0 (by rw [abs_zero]; exact (half_pos hc).le), zero_add]
    exact hz x
  · intro y
    simpa only [Φ.apply_symm_apply] using (hmatch (Φ.symm y)).symm

/-- The moving-level comparison used in `RegularBandAdjustment`, with an
arbitrarily prescribed bound on the mapped tracks in both directions. Only
control away from the central strip and positivity at the moving zeros are
required, as in `exists_supported_adjustment_moving_sublevels`. -/
public theorem exists_small_supported_adjustment_moving_sublevels
    (C : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (M × ℝ) N ∞) (hw : 0 < w)
    (hsource : univ ×ˢ Ioo (-w) w ⊆ C.source) {p : N → ℝ}
    (hp : ∀ x, ∀ t ∈ Ioo (-w) w, p (C (x, t)) = t)
    (hgap : ∃ b > 0, ∀ y ∉ C '' (univ ×ˢ Ioo (-w) w), b ≤ |p y|)
    (hF : ContinuousOn F (C '' (univ ×ˢ Icc (-(w / 2)) (w / 2)))) (hε : 0 < ε) :
    ∃ η > 0, ∀ δ : ℝ, |δ| < η → ∀ g : N → ℝ,
      (∀ x, ∀ t ∈ Ioo (-w) w, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (g ∘ C) (x, t)) →
      (∀ x, ∀ t ∈ Ioo (-w) w, g (C (x, t)) = δ → 0 < deriv (fun s ↦ g (C (x, s))) t) →
      (∀ y, 2 * η ≤ |p y| → |g y - p y| < η) →
      ∃ e : Diffeomorph J J N N ∞,
        HasSmallSupportedHomotopy e (C '' (univ ×ˢ Icc (-(w / 2)) (w / 2))) F ε ∧
        (∀ y ∉ C '' (univ ×ˢ Icc (-(w / 2)) (w / 2)), e y = y ∧ e.symm y = y) ∧
        (∀ y, g (e y) < δ ↔ p y < δ) ∧ (∀ y, p (e.symm y) < δ ↔ g y < δ) ∧
        (∀ y, g (e y) = δ ↔ p y = δ) ∧ (∀ y, p (e.symm y) = δ ↔ g y = δ) := by
  obtain ⟨a, ha, haw, h⟩ :=
    exists_small_supported_adjustment_of_deriv_pos_at_zero C hw hsource hp hF (half_pos hε)
  obtain ⟨b, hb, hgap⟩ := hgap
  let η := min a b / 2
  have hη : 0 < η := half_pos (lt_min ha hb)
  have hmin : 2 * η = min a b := mul_div_cancel₀ _ two_ne_zero
  have hηa : 2 * η ≤ a := hmin.trans_le (min_le_left _ _)
  have hηb : 2 * η ≤ b := hmin.trans_le (min_le_right _ _)
  refine ⟨η, hη, ?_⟩
  intro δ hδ
  let S := C '' (univ ×ˢ Icc (-(w / 2)) (w / 2))
  have single (g : N → ℝ)
      (hg : ∀ x, ∀ t ∈ Ioo (-w) w, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (g ∘ C) (x, t))
      (hd : ∀ x, ∀ t ∈ Ioo (-w) w, g (C (x, t)) = δ → 0 < deriv (fun s ↦ g (C (x, s))) t)
      (herr : ∀ y, 2 * η ≤ |p y| → |g y - p y| < η) :
      ∃ e : Diffeomorph J J N N ∞, HasSmallSupportedHomotopy e S F (ε / 2) ∧
        (∀ y ∉ S, e y = y ∧ e.symm y = y) ∧
        (∀ y, g (e y) < δ ↔ p y < 0) ∧ (∀ y, g (e y) = δ ↔ p y = 0) := by
    have hsign (y : N) (hy : 2 * η ≤ |p y|) :
        (g y - δ < 0 ↔ p y < 0) ∧ g y ≠ δ := by
      obtain ⟨h₁, h₂⟩ := abs_lt.mp (herr y hy)
      obtain ⟨h₃, h₄⟩ := abs_lt.mp hδ
      rcases le_abs.mp hy with h | h
      · have hpos : δ < g y := by linarith
        exact ⟨iff_of_false (by linarith) (by linarith), hpos.ne'⟩
      · have hneg : g y < δ := by linarith
        exact ⟨iff_of_true (by linarith) (by linarith), hneg.ne⟩
    have ho (y) (hy : y ∉ C '' (univ ×ˢ Ioo (-w) w)) := hsign y (hηb.trans (hgap y hy))
    let k (y : N) := g y - δ
    have hk (x) (t) (ht : t ∈ Ioo (-w) w) :
        ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (k ∘ C) (x, t) :=
      (show ContDiffAt ℝ ∞ (fun u : ℝ ↦ u - δ) (g (C (x, t))) from
        contDiffAt_id.sub contDiffAt_const).contMDiffAt.comp_of_eq (hg x t ht) rfl
    have hdk (x) (t) (ht : t ∈ Ioo (-w) w) (hz : k (C (x, t)) = 0) :
        0 < deriv (fun s ↦ k (C (x, s))) t := by
      unfold k
      rw [deriv_sub_const]
      exact hd x t ht (sub_eq_zero.mp hz)
    have hends (x) : k (C (x, -a)) < 0 ∧ 0 < k (C (x, a)) := by
      have h₁ := hp x (-a) ⟨neg_lt_neg haw, (neg_lt_zero.mpr ha).trans hw⟩
      have h₂ := hp x a ⟨(neg_lt_zero.mpr hw).trans ha, haw⟩
      have hneg := hsign (C (x, -a)) (by rw [h₁, abs_neg, abs_of_pos ha]; exact hηa)
      have hpos := hsign (C (x, a)) (by rw [h₂, abs_of_pos ha]; exact hηa)
      refine ⟨hneg.1.mpr (by rw [h₁]; exact neg_lt_zero.mpr ha), ?_⟩
      exact (le_of_not_gt fun h ↦ (h₂.trans_gt ha).not_gt (hpos.1.mp h)).lt_of_ne
        (Ne.symm (sub_ne_zero.mpr hpos.2))
    obtain ⟨e, hhom, hfix, hzero, hmatch, _⟩ := h k hk hdk hends (fun y hy ↦ (ho y hy).1)
    have hm (y) : g (e y) < δ ↔ p y < 0 := sub_neg.symm.trans (hmatch y)
    have hsub : univ ×ˢ Icc (-(w / 2)) (w / 2) ⊆ (univ : Set M) ×ˢ Ioo (-w) w :=
      prod_mono subset_rfl (Icc_subset_Ioo (neg_lt_neg (half_lt_self hw)) (half_lt_self hw))
    refine ⟨e, hhom, hfix, hm, fun y ↦ ⟨level_eq_of_sublevel C hsource hp hd
      (fun z hz ↦ (ho z hz).2) e (fun z hz ↦ (hfix z (fun h ↦ hz (image_mono hsub h))).1) hm,
      ?_⟩⟩
    intro hy
    have hmem : y ∈ C '' (univ ×ˢ Ioo (-w) w) := by
      by_contra hn
      have hby := hgap y hn
      rw [hy, abs_zero] at hby
      exact hb.not_ge hby
    obtain ⟨⟨x, t⟩, ht, rfl⟩ := hmem
    rw [hp x t ht.2] at hy
    rw [hy]
    exact sub_eq_zero.mp (hzero x)
  intro g hg hd herr
  have hpc (x) (t) (ht : t ∈ Ioo (-w) w) :
      ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (p ∘ C) (x, t) := by
    apply contMDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)]
      with z hz using hp z.1 z.2 hz
  have hpd (x) (t) (ht : t ∈ Ioo (-w) w) : 0 < deriv (fun s ↦ p (C (x, s))) t := by
    have he : (fun s ↦ p (C (x, s))) =ᶠ[𝓝 t] id :=
      (isOpen_Ioo.eventually_mem ht).mono fun s hs ↦ hp x s hs
    rw [he.deriv_eq, deriv_id]
    exact one_pos
  obtain ⟨e₁, hhom₁, hfix₁, hlt₁, heq₁⟩ := single p hpc (fun x t ht _ ↦ hpd x t ht)
    (fun _ _ ↦ by rw [sub_self, abs_zero]; exact hη)
  obtain ⟨e₂, hhom₂, hfix₂, hlt₂, heq₂⟩ := single g hg hd herr
  let e := e₁.symm.trans e₂
  have hlt (y) : g (e y) < δ ↔ p y < δ := by
    simpa only [e, Diffeomorph.coe_trans, comp_apply, e₁.apply_symm_apply] using
      (hlt₂ (e₁.symm y)).trans (hlt₁ (e₁.symm y)).symm
  have heq (y) : g (e y) = δ ↔ p y = δ := by
    simpa only [e, Diffeomorph.coe_trans, comp_apply, e₁.apply_symm_apply] using
      (heq₂ (e₁.symm y)).trans (heq₁ (e₁.symm y)).symm
  have hhom := hhom₂.comp hhom₁.symm
  rw [add_halves] at hhom
  refine ⟨e, hhom, ?_, hlt, ?_, heq, ?_⟩
  · intro y hy
    change e₂ (e₁.symm y) = y ∧ e₁ (e₂.symm y) = y
    rw [(hfix₁ y hy).2, (hfix₂ y hy).2]
    exact ⟨(hfix₂ y hy).1, (hfix₁ y hy).1⟩
  · intro y
    simpa only [e.apply_symm_apply] using (hlt (e.symm y)).symm
  · intro y
    simpa only [e.apply_symm_apply] using (heq (e.symm y)).symm

end LeanGeometry.Ilmanen1995
