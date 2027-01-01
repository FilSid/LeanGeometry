module

public import LeanGeometry.Ilmanen1995.MaterialProjection
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Topology.Connected.LocallyConnected

/-! # Control of all projected tracks on a material disk

Ilmanen (1995), p. 24. Use a common normal label on the collar as anchor.
The ambient radius needed to cover a track is proportional to the radius
of its own disk, with a single constant on the compact atlas window.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A labelled selector with a uniform ambient Lipschitz estimate on each fibre ball. -/
public structure ControlledSheetProjection (A : EmbeddedShrinkerChartAtlas E) (K : Set A.manifold) where
  radius : ℝ
  pos : 0 < radius
  L : ℝ
  Lpos : 0 < L
  P : A.manifold → E → A.manifold
  lip : ∀ x ∈ K, ∀ z ∈ ball (A.immersion x) radius, ∀ w ∈ ball (A.immersion x) radius,
    dist (A.immersion (P x z)) (A.immersion (P x w)) ≤ L * dist z w
  patch : ∀ x ∈ K, ∃ (V U : Set A.manifold) (p : E → A.manifold),
    IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsOpen U ∧
    ∀ y ∈ V, ∀ z ∈ ball (A.immersion y) radius,
      P y z = p z ∧ ContMDiffAt 𝓘(ℝ, E) IP ∞ p z ∧ P y z ∈ U ∧
      z - A.immersion (P y z) ∈ TauCeti.normalSubspace IP A.immersion (P y z) ∧
      (∀ w ∈ U, w ≠ P y z → dist z (A.immersion (P y z)) < dist z (A.immersion w)) ∧
      (z - A.immersion y ∈ TauCeti.normalSubspace IP A.immersion y → P y z = y)

/-- Compactness is used before choosing the material maps or their disks. -/
public theorem EmbeddedShrinkerChartAtlas.nonempty_controlledSheetProjection
    (A : EmbeddedShrinkerChartAtlas E) {K : Set A.manifold} (hK : IsCompact K) :
    Nonempty (ControlledSheetProjection A K) := by
  obtain ⟨ε, hε, P, s, V, U, p, hc, hp⟩ := A.exists_uniform_nearest_projection hK
  have hloc (x : K) : ∃ (W : Set A.manifold) (r C : ℝ), W ∈ 𝓝 x.val ∧ 0 < r ∧
      ∀ y ∈ W, ∀ z ∈ ball (A.immersion y) r, ∀ w ∈ ball (A.immersion y) r,
        dist (A.immersion (P y z)) (A.immersion (P y w)) ≤ C * dist z w := by
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hc x.property)
    have hd : ContDiffAt ℝ 1 (A.immersion ∘ p i) (A.immersion x.val) :=
      (contMDiffAt_iff_contDiffAt.mp (A.contMDiff_immersion.contMDiffAt.comp _
        ((hp i hi).2.2.2 _ hx _ (mem_ball_self hε)).2.1)).of_le (by decide)
    obtain ⟨C, B, hB, hLip⟩ := hd.exists_lipschitzOnWith
    obtain ⟨d, hd, hdB⟩ := Metric.mem_nhds_iff.mp hB
    let W := V i ∩ A.immersion ⁻¹' ball (A.immersion x.val) (d / 2)
    refine ⟨W, min ε (d / 2), C, inter_mem ((hp i hi).1.mem_nhds hx)
      (A.continuous_immersion.continuousAt (ball_mem_nhds _ (half_pos hd))),
      lt_min hε (half_pos hd), ?_⟩
    intro y hy z hz w hw
    have aux (v) (hv : v ∈ ball (A.immersion y) (min ε (d / 2))) : P y v = p i v ∧ v ∈ B := by
      obtain ⟨he, hr⟩ := lt_min_iff.mp (mem_ball.mp hv)
      exact ⟨((hp i hi).2.2.2 _ hy.1 _ (mem_ball.mpr he)).1,
        hdB (mem_ball.mpr ((dist_triangle _ (A.immersion y) _).trans_lt
          ((add_lt_add hr (mem_ball.mp hy.2)).trans_eq (add_halves d))))⟩
    rw [(aux z hz).1, (aux w hw).1]
    exact hLip.dist_le_mul _ (aux z hz).2 _ (aux w hw).2
  choose W r C hW hr hL using hloc
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx ↦ W ⟨x,hx⟩) (fun x hx ↦ hW ⟨x,hx⟩)
  have he' : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
  have hr' : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ i ∈ t, u ∈ Ioo 0 (r i) :=
    (eventually_all_finite t.finite_toSet).mpr fun i _ ↦ Ioo_mem_nhdsGT (hr i)
  obtain ⟨δ, he, hδr⟩ := (he'.and hr').exists
  obtain ⟨L, hLp, hLC⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((eventually_all_finite t.finite_toSet).mpr fun i _ ↦ eventually_ge_atTop (C i))).exists
  refine ⟨⟨δ, he.1, L, hLp, P, ?_, ?_⟩⟩
  · intro y hy z hz w hw
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ht hy)
    have hsub := ball_subset_ball (x := A.immersion y) (hδr i hi).2.le
    exact (hL i y hyi z (hsub hz) w (hsub hw)).trans
      (mul_le_mul_of_nonneg_right (hLC i hi) dist_nonneg)
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hc hx)
  obtain ⟨ho, hs, hu, h⟩ := hp i hi
  exact ⟨V i, U i, p i, ho, hxi, hs, hu, fun y hy z hz ↦ h y hy z (ball_subset_ball he.2.le hz)⟩

namespace ControlledSheetProjection

variable {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold} (q : ControlledSheetProjection A K)

/-- The selector is constant in the label on connected disks for a fixed ambient
argument lying in every fibre ball. This does not identify overlapping sheets. -/
public theorem eq_on_disk {T : Set A.manifold} (hT : IsPreconnected T) (hTK : T ⊆ K)
    {z : E} (hz : ∀ y ∈ T, z ∈ ball (A.immersion y) q.radius)
    {a b : A.manifold} (ha : a ∈ T) (hb : b ∈ T) : q.P a z = q.P b z := by
  refine hT.induction₂ (fun x y ↦ q.P x z = q.P y z) ?_
    (fun _ _ _ _ _ _ ↦ Eq.trans) (fun _ _ _ _ ↦ Eq.symm) ha hb
  intro x hx
  obtain ⟨V, _, _, ho, hV, _, _, hp⟩ := q.patch _ (hTK hx)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hV), self_mem_nhdsWithin] with y hy hyT
  exact (hp _ hV _ (hz _ hx)).1.trans (hp _ hy _ (hz _ hyT)).1.symm

end ControlledSheetProjection
end LeanGeometry.Ilmanen1995

namespace LeanGeometry.Ilmanen1995.ControlledSheetProjection

open Filter Function Metric Set Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold} (q : ControlledSheetProjection A K)

/-- The straight ambient deformation reprojected on the labelled sheet. -/
@[expose] public noncomputable def slide (t : unitInterval) (y : A.manifold) (z : E) :=
  q.P y (A.immersion y + (1 - (t : ℝ)) • (z - A.immersion y))

omit [FiniteDimensional ℝ E] in
private theorem segment_mem {b v w : E} {r : ℝ} (t : unitInterval)
    (hv : v ∈ ball b r) (hw : w ∈ ball b r) : v + (1 - (t : ℝ)) • (w - v) ∈ ball b r := by
  rw [show v + (1 - (t : ℝ)) • (w - v) = (t : ℝ) • v + (1 - (t : ℝ)) • w by module]
  exact convex_ball b r hv hw t.property.1 (sub_nonneg.mpr t.property.2) (add_sub_cancel ..)

/-- Compare with the parallel segment from the collar anchor to its normal lift.
The lift need not be on the filled surface. Its normal displacement is not charged. -/
public theorem slide_mem_ball {T : Set A.manifold} (hT : IsPreconnected T) (hTK : T ⊆ K)
    {b : A.manifold} (hb : b ∈ T) {p : E}
    (hn : p - A.immersion b ∈ TauCeti.normalSubspace IP A.immersion b)
    {r : ℝ} (hr : r ≤ q.radius)
    (hG : ∀ y ∈ T, A.immersion y ∈ ball (A.immersion b) r)
    (hp : ∀ y ∈ T, p ∈ ball (A.immersion y) q.radius)
    {y : A.manifold} (hy : y ∈ T) {z : E} (hz : z ∈ ball (A.immersion y) q.radius)
    (hsmall : z ∈ ball p r) (t : unitInterval) :
    A.immersion (q.slide t y z) ∈ ball (A.immersion b) (q.L * r) := by
  let v := A.immersion b + (1 - (t : ℝ)) • (p - A.immersion b)
  have hv (x) (hx : x ∈ T) : v ∈ ball (A.immersion x) q.radius := by
    apply segment_mem t _ (hp _ hx)
    rw [mem_ball, dist_comm]
    exact (mem_ball.mp (hG x hx)).trans_le hr
  have he : q.P y v = b := by
    rw [q.eq_on_disk hT hTK hv hy hb]
    obtain ⟨_, _, _, _, hx, _, _, h⟩ := q.patch _ (hTK hb)
    apply (h _ hx _ (hv _ hb)).2.2.2.2.2
    simp only [v, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ hn
  apply mem_ball.mpr
  have h := q.lip y (hTK hy) _ (segment_mem t (mem_ball_self q.pos) hz) v (hv y hy)
  rw [he] at h
  refine h.trans_lt (mul_lt_mul_of_pos_left ?_ q.Lpos)
  rw [dist_eq_norm, ← dist_zero_right]
  unfold v
  rw [show A.immersion y + (1 - (t : ℝ)) • (z - A.immersion y) -
      (A.immersion b + (1 - (t : ℝ)) • (p - A.immersion b)) =
      A.immersion y - A.immersion b + (1 - (t : ℝ)) •
        (z - p - (A.immersion y - A.immersion b)) by module]
  apply mem_ball.mp (segment_mem t _ _)
  · simpa only [mem_ball, dist_zero_right, ← dist_eq_norm] using hG y hy
  · simpa only [mem_ball, dist_zero_right, ← dist_eq_norm] using hsmall

/-- On the entire comparison domain the same deformation gives the relative
projection homotopy and the disk estimates. -/
public theorem slide_spec {X : Type*} [TopologicalSpace X] (f : X → A.manifold) (F : X → E)
    (hf : Continuous f) (hF : Continuous F) (hfK : ∀ x, f x ∈ K)
    (hclose : ∀ x, dist (F x) (A.immersion (f x)) < q.radius) :
    let H := fun u : unitInterval × X ↦ q.slide u.1 (f u.2) (F u.2)
    Continuous H ∧ (∀ x, H (1, x) = f x) ∧
    (∀ x, F x - A.immersion (f x) ∈ TauCeti.normalSubspace IP A.immersion (f x) →
      ∀ t, H (t, x) = f x) ∧
    (∀ t x, dist (A.immersion (H (t, x))) (A.immersion (f x)) ≤
      2 * (1 - (t : ℝ)) * dist (F x) (A.immersion (f x))) ∧
    ∀ x, ∃ (U : Set A.manifold) (p : E → A.manifold),
      IsOpen U ∧ f x ∈ U ∧ ContMDiffAt 𝓘(ℝ, E) IP ∞ p (F x) ∧
      ∀ᶠ y in 𝓝 x, H (0, y) = p (F y) ∧ H (0, y) ∈ U ∧
        F y - A.immersion (H (0, y)) ∈ TauCeti.normalSubspace IP A.immersion (H (0, y)) ∧
        ∀ w ∈ U, w ≠ H (0, y) →
          dist (F y) (A.immersion (H (0, y))) < dist (F y) (A.immersion w) := by
  intro H
  let G := A.immersion ∘ f
  let Z (u : unitInterval × X) := G u.2 + (1 - (u.1 : ℝ)) • (F u.2 - G u.2)
  have hG : Continuous G := A.continuous_immersion.comp hf
  have hZ : Continuous Z := (hG.comp continuous_snd).add
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((hF.comp continuous_snd).sub (hG.comp continuous_snd)))
  have hd (t : unitInterval) (x) :
      dist (Z (t, x)) (G x) = (1 - (t : ℝ)) * dist (F x) (G x) := by
    simp only [Z, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr t.2.2)]
  have hb (t : unitInterval) (x) : Z (t, x) ∈ ball (A.immersion (f x)) q.radius :=
    segment_mem t (mem_ball_self q.pos) (mem_ball.mpr (hclose x))
  have hfix (t : unitInterval) (x) (hn : Z (t, x) - G x ∈
      TauCeti.normalSubspace IP A.immersion (f x)) : H (t, x) = f x := by
    obtain ⟨_, _, _, _, hx, _, _, hp⟩ := q.patch _ (hfK x)
    exact (hp _ hx _ (hb t x)).2.2.2.2.2 hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.mpr ?_
    rintro ⟨t, x⟩
    obtain ⟨_, _, _, ho, hx, _, _, h⟩ := q.patch _ (hfK x)
    have hp := (h _ hx _ (hb t x)).2.1.continuousAt
    apply (hp.comp (hZ.continuousAt (x := (t, x)))).congr_of_eventuallyEq
    filter_upwards [(hf.comp continuous_snd).continuousAt.eventually
      (ho.eventually_mem hx)] with u hu
    exact (h _ hu _ (hb u.1 u.2)).1
  · intro x
    apply hfix
    simp [Z]
  · intro x hn t
    apply hfix
    simp only [Z, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ hn
  · intro t x
    obtain ⟨_, _, _, _, hx, hs, _, h⟩ := q.patch _ (hfK x)
    have hmin := (h _ hx _ (hb t x)).2.2.2.2.1
    have hm : dist (Z (t, x)) (A.immersion (H (t, x))) ≤ dist (Z (t, x)) (G x) := by
      by_cases he : f x = H (t, x)
      · rw [← he]; exact le_rfl
      exact (hmin _ (hs hx) he).le
    apply (dist_triangle _ (Z (t, x)) _).trans
    rw [dist_comm _ (Z (t, x)), mul_assoc, show A.immersion (f x) = G x from rfl, ← hd]
    exact (add_le_add_left hm _).trans_eq (two_mul _).symm
  intro x
  obtain ⟨_, U, p, ho, hx, hs, hu, h⟩ := q.patch _ (hfK x)
  refine ⟨U, p, hu, hs hx, (h _ hx _ (mem_ball.mpr (hclose x))).2.1, ?_⟩
  filter_upwards [hf.continuousAt.eventually (ho.eventually_mem hx)] with y hy
  obtain ⟨he, _, hmem, hn, hm, _⟩ := h _ hy _ (mem_ball.mpr (hclose y))
  have heq : H (0, y) = q.P (f y) (F y) := by simp [H, slide]
  rw [heq]
  exact ⟨he, hmem, hn, hm⟩

end LeanGeometry.Ilmanen1995.ControlledSheetProjection

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold
local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {ι : Type} {V : Opens A.manifold}
    {F : A.manifold → E} {T : ι → Opens A.manifold} {s : ι → ℝ}
    {b : ι → A.manifold} {L : ℝ} {H : unitInterval × V → A.manifold}

/-- A projection on the *whole* comparison neighbourhood, in atlas coordinates.
The same ball controls every time, including the raw and replacement images. -/
public structure IsCoveredProjection (A : EmbeddedShrinkerChartAtlas E) (F : A.manifold → E)
    (V : Opens A.manifold) (T : ι → Opens A.manifold) (s : ι → ℝ)
    (b : ι → A.manifold) (L : ℝ) (H : unitInterval × V → A.manifold) : Prop where
  continuous : Continuous H
  one : ∀ x : V, H (1, x) = x.val
  fixed : ∀ x : V, (∀ i, x.val ∉ T i) → ∀ t, H (t, x) = x.val
  dist_le : ∀ t x, dist (A.immersion (H (t, x))) (A.immersion x.val) ≤
    2 * (1 - (t : ℝ)) * dist (F x.val) (A.immersion x.val)
  nearest : ∀ x : V, ∃ (U : Set A.manifold) (p : E → A.manifold),
    IsOpen U ∧ x.val ∈ U ∧ ContMDiffAt 𝓘(ℝ, E) IP ∞ p (F x.val) ∧
    ∀ᶠ y in 𝓝 x, H (0, y) = p (F y.val) ∧ H (0, y) ∈ U ∧
      F y.val - A.immersion (H (0, y)) ∈ TauCeti.normalSubspace IP A.immersion (H (0, y)) ∧
      ∀ w ∈ U, w ≠ H (0, y) → dist (F y.val) (A.immersion (H (0, y))) < dist (F y.val) (A.immersion w)
  anchor : ∀ i, b i ∈ T i
  sub : ∀ i, T i ≤ V
  conn : ∀ i, IsPreconnected (T i : Set A.manifold)
  cover : ∀ i, ∀ x : V, x.val ∈ T i → ∀ t,
    A.immersion (H (t, x)) ∈ ball (A.immersion (b i)) (L * s i)

/-- Pass from the normal collar anchors to a single controlled projection. -/
public theorem ControlledSheetProjection.isCoveredProjection_slide {K : Set A.manifold}
    (q : ControlledSheetProjection A K) (hV : (V : Set A.manifold) ⊆ K)
    (hF : ContinuousOn F V) (hc : ∀ x ∈ V, dist (F x) (A.immersion x) < q.radius)
    (hfix : ∀ x ∈ V, (∀ i, x ∉ T i) → F x - A.immersion x ∈ TauCeti.normalSubspace IP A.immersion x)
    (c : ι → E) (hb : ∀ i, b i ∈ T i) (hs : ∀ i, s i ≤ q.radius)
    (ht : ∀ i, T i ≤ V) (hconn : ∀ i, IsPreconnected (T i : Set A.manifold))
    (hn : ∀ i, c i - A.immersion (b i) ∈ TauCeti.normalSubspace IP A.immersion (b i))
    (hA : ∀ i, ∀ x ∈ T i, A.immersion x ∈ ball (A.immersion (b i)) (s i))
    (hp : ∀ i, ∀ x ∈ T i, dist (A.immersion x) (c i) < q.radius)
    (hball : ∀ i, ∀ x ∈ T i, F x ∈ ball (c i) (s i)) :
    IsCoveredProjection A F V T s b q.L (fun u ↦ q.slide u.1 u.2.val (F u.2.val)) := by
  obtain ⟨h, he, hf, hd, hmin⟩ := q.slide_spec (fun x : V ↦ x.val) (fun x : V ↦ F x.val)
    continuous_subtype_val (continuousOn_iff_continuous_domRestrict.mp hF)
    (fun x ↦ hV x.property) (fun x ↦ hc _ x.property)
  refine ⟨h, he, fun x hx ↦ hf x (hfix _ x.property hx), hd, hmin, hb, ht, hconn, ?_⟩
  intro i x hx t
  exact q.slide_mem_ball (hconn i) (fun _ hy ↦ hV (ht i hy)) (hb i) (hn i) (hs i)
    (hA i) (fun y hy ↦ mem_ball.mpr ((dist_comm ..).trans_lt (hp i y hy))) hx
    (mem_ball.mpr (hc _ x.property)) (hball i _ hx) t

/-- Existence form of the controlled comparison on the whole domain. -/
public theorem ControlledSheetProjection.exists_coveredProjection {K : Set A.manifold}
    (q : ControlledSheetProjection A K) (hV : (V : Set A.manifold) ⊆ K)
    (hF : ContinuousOn F V) (hc : ∀ x ∈ V, dist (F x) (A.immersion x) < q.radius)
    (hfix : ∀ x ∈ V, (∀ i, x ∉ T i) → F x - A.immersion x ∈ TauCeti.normalSubspace IP A.immersion x)
    (c : ι → E) (hb : ∀ i, b i ∈ T i) (hs : ∀ i, s i ≤ q.radius)
    (ht : ∀ i, T i ≤ V) (hconn : ∀ i, IsPreconnected (T i : Set A.manifold))
    (hn : ∀ i, c i - A.immersion (b i) ∈ TauCeti.normalSubspace IP A.immersion (b i))
    (hA : ∀ i, ∀ x ∈ T i, A.immersion x ∈ ball (A.immersion (b i)) (s i))
    (hp : ∀ i, ∀ x ∈ T i, dist (A.immersion x) (c i) < q.radius)
    (hball : ∀ i, ∀ x ∈ T i, F x ∈ ball (c i) (s i)) :
    ∃ H, IsCoveredProjection A F V T s b q.L H := by
  exact ⟨_, q.isCoveredProjection_slide hV hF hc hfix c hb hs ht hconn hn hA hp hball⟩

namespace IsCoveredProjection

/-- Enlarge each disk only on the component of its anchor. The enlargements
need not be pairwise disjoint. They are open, and have the same ambient cover. -/
public theorem exists_enlargement (h : IsCoveredProjection A F V T s b L H) :
    ∃ W : ι → Set A.manifold, (∀ i, IsOpen (W i) ∧ IsPreconnected (W i) ∧
      (T i : Set A.manifold) ⊆ W i ∧ W i ⊆ A.immersion ⁻¹' ball (A.immersion (b i)) (L * s i)) ∧
      (∀ i, ∀ x : V, x.val ∈ T i → ∀ t, H (t, x) ∈ W i) ∧
      ∀ R : Set A.manifold, (⋃ i, W i) ⊆ R → ∀ x : V,
        (∀ t, H (t, x) ∈ R ↔ x.val ∈ R) ∧ (x.val ∉ R → ∀ t, H (t, x) = x.val) := by
  let := ChartedSpace.locallyConnectedSpace Plane A.manifold
  let B := fun i ↦ A.immersion ⁻¹' ball (A.immersion (b i)) (L * s i)
  let W := fun i ↦ connectedComponentIn (B i) (b i)
  have hsub (i) : (T i : Set A.manifold) ⊆ W i := by
    apply (h.conn i).subset_connectedComponentIn (h.anchor i)
    intro x hx
    have he := h.cover i ⟨x, h.sub i hx⟩ hx 1
    rw [h.one] at he
    exact he
  have hin (i) (x : V) (hx : x.val ∈ T i) (t) : H (t, x) ∈ W i := by
    let f := fun u : unitInterval ↦ H (u, x)
    have hc : Continuous f := h.continuous.comp (continuous_id.prodMk continuous_const)
    have hr : IsPreconnected (range f) := isPreconnected_range hc
    have hB : range f ⊆ B i := by
      rintro _ ⟨u, rfl⟩
      exact h.cover i x hx u
    unfold W
    rw [connectedComponentIn_eq (hsub i hx)]
    exact hr.subset_connectedComponentIn ⟨1, h.one x⟩ hB (mem_range_self t)
  refine ⟨W, fun i ↦ ⟨(isOpen_ball.preimage A.continuous_immersion).connectedComponentIn,
    isPreconnected_connectedComponentIn, hsub i, connectedComponentIn_subset _ _⟩, hin, ?_⟩
  intro R hR x
  by_cases hx : ∃ i, x.val ∈ T i
  · obtain ⟨i, hi⟩ := hx
    have hm := hR (mem_iUnion.mpr ⟨i, hsub i hi⟩)
    exact ⟨fun t ↦ iff_of_true (hR (mem_iUnion.mpr ⟨i, hin i x hi t⟩)) hm,
      fun hn ↦ (hn hm).elim⟩
  have he := h.fixed x (not_exists.mp hx)
  exact ⟨fun t ↦ by rw [he], fun _ ↦ he⟩

/-- Restrict the given slide to the cut, retaining both its domain disks and its formula. -/
public theorem isMaterialProjectionOn (h : IsCoveredProjection A F V T s b L H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] {X : M → E} {U : Opens M}
    (g : Diffeomorph IP IP V U ∞) (he : ∀ y : V, F y.val = X (g y).val)
    {t : Finset ι} {c : ι → E} (hdisj : Pairwise (Disjoint on fun i ↦ (T i : Set A.manifold)))
    (hT : ∀ i, Nonempty (Diffeomorph IP IP (T i) CollaredRegion.modelDisk ∞))
    (hball : ∀ i, ∀ y ∈ T i, i ∈ t ∧ F y ∈ ball (c i) (s i)) {B : Set M} (hB : B ⊆ U) :
    IsMaterialProjectionOn A X g B hB t c s T
      (fun u ↦ H (u.1, g.symm ⟨u.2.val, hB u.2.property⟩)) := by
  let f := fun x : B ↦ g.symm ⟨x.val, hB x.property⟩
  have hf : Continuous f := g.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hx (x : B) : F (f x).val = X x.val := by rw [he]; simp only [f, g.apply_symm_apply]
  refine ⟨hdisj, fun i ↦ ⟨h.sub i, hT i⟩, ?_,
    h.continuous.comp (continuous_fst.prodMk (hf.comp continuous_snd)),
    fun x ↦ h.one (f x), fun x ↦ h.fixed (f x), ?_, ?_⟩
  · intro i y hy
    rw [← he]
    exact hball i _ hy
  · intro t x
    rw [← hx]
    exact h.dist_le t (f x)
  intro x
  obtain ⟨W, p, ho, hw, hd, hp⟩ := h.nearest (f x)
  rw [hx] at hd
  refine ⟨W, p, ho, hw, hd, ?_⟩
  filter_upwards [hf.continuousAt.eventually hp] with y hy
  rw [← hx]
  exact hy

/-- Restricting to any later material cut recovers the existing client's exact predicate. -/
public theorem hasMaterialProjection (h : IsCoveredProjection A F V T s b L H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] {X : M → E} {U : Opens M}
    (g : Diffeomorph IP IP V U ∞) (he : ∀ y : V, F y.val = X (g y).val)
    {t : Finset ι} {c : ι → E} (hdisj : Pairwise (Disjoint on fun i ↦ (T i : Set A.manifold)))
    (hT : ∀ i, Nonempty (Diffeomorph IP IP (T i) CollaredRegion.modelDisk ∞))
    (hball : ∀ i, ∀ y ∈ T i, i ∈ t ∧ F y ∈ ball (c i) (s i)) {B : Set M} (hB : B ⊆ U) :
    HasMaterialProjection A X g B hB t c s :=
  ⟨T, _, h.isMaterialProjectionOn g he hdisj hT hball hB⟩

end IsCoveredProjection
end LeanGeometry.Ilmanen1995
