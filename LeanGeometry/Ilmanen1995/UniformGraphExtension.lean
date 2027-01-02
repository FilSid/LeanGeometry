module

public import LeanGeometry.Ilmanen1995.TransverseComponentGraphs
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! # Uniform extension of component graphs over a compact transverse region -/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : OrthonormalBasis (Fin 3) ℝ E) {S K : Set E} {z : P}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem uniform_radius (hK : IsCompact K) (p : E → ℝ → Prop)
    (hm : ∀ x r t, r ≤ t → p x t → p x r)
    (hl : ∀ x ∈ K, ∃ t > 0, ∀ᶠ y in 𝓝[K] x, p y t) :
    ∃ t > 0, ∀ y ∈ K, p y t := by
  apply hK.induction_on (p := fun A ↦ ∃ t > 0, ∀ y ∈ A, p y t)
  · exact ⟨1, zero_lt_one, fun _ h ↦ h.elim⟩
  · rintro A B hab ⟨t, ht, h⟩
    exact ⟨t, ht, fun x hx ↦ h x (hab hx)⟩
  · rintro A B ⟨r, hr, ha⟩ ⟨t, ht, hb⟩
    refine ⟨min r t, lt_min hr ht, ?_⟩
    rintro x (hx|hx)
    · exact hm x _ _ (min_le_left ..) (ha x hx)
    · exact hm x _ _ (min_le_right ..) (hb x hx)
  · intro x hx
    obtain ⟨t, ht, he⟩ := hl x hx
    exact ⟨{y | p y t}, he, t, ht, fun _ h ↦ h⟩

omit [FiniteDimensional ℝ E] in
private theorem uniform_sections (hK : IsCompact K) (hS : K ⊆ S)
    (hl : ∀ p ∈ K, ∃ (B : Set E) (Ω : Set P) (u : P → ℝ),
      B ∈ 𝓝 p ∧ InjOn (frameCoord e) (S ∩ B) ∧
      IsOpen Ω ∧ frameCoord e p ∈ Ω ∧ frameGraphParam e u (frameCoord e p) = p ∧
      IsClassicalShrinkerGraphOn u Ω ∧ frameGraphParam e u '' Ω ⊆ S) :
    ∃ δ > 0, ∃ r > 0, 4 * r ≤ δ ∧
      (∀ p ∈ K, InjOn (frameCoord e) (S ∩ ball p (3 * δ))) ∧
      ∀ p ∈ K, ∃ u : P → ℝ, IsClassicalShrinkerGraphOn u (ball (frameCoord e p) r) ∧
        frameGraphParam e u (frameCoord e p) = p ∧
        frameGraphParam e u '' ball (frameCoord e p) r ⊆ S ∩ ball p δ := by
  have hi : ∃ δ > 0, ∀ p ∈ K, InjOn (frameCoord e) (S ∩ ball p (3 * δ)) := by
    refine uniform_radius hK (fun p δ ↦ InjOn (frameCoord e) (S ∩ ball p (3 * δ))) ?_ ?_
    · intro p r t h h'
      exact h'.mono (inter_subset_inter_right _ (ball_subset_ball (by linarith)))
    · intro p hp
      obtain ⟨B, _, _, hB, hBi, _⟩ := hl p hp
      obtain ⟨t, ht, hsub⟩ := Metric.mem_nhds_iff.mp hB
      refine ⟨t/6, by linarith, ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p (half_pos ht))] with x hx
      refine hBi.mono (inter_subset_inter_right _ (Subset.trans ?_ hsub))
      intro y hy
      exact mem_ball.mpr (by linarith [dist_triangle y x p, mem_ball.mp hx, mem_ball.mp hy])
  obtain ⟨δ, hδ, hi⟩ := hi
  let A (p : E) (r : ℝ) := ∃ u : P → ℝ, IsClassicalShrinkerGraphOn u (ball (frameCoord e p) r) ∧
    frameGraphParam e u (frameCoord e p) = p ∧
    frameGraphParam e u '' ball (frameCoord e p) r ⊆ S ∩ ball p δ
  have hm (x : E) (r t : ℝ) (hrt : r ≤ t) (h : A x t) : A x r := by
    obtain ⟨u, hu, hx, hs⟩ := h
    have hsub := ball_subset_ball (x := frameCoord e x) hrt
    exact ⟨u, ⟨hu.1.mono hsub, fun y hy ↦ hu.2 y (hsub hy)⟩, hx, (image_mono hsub).trans hs⟩
  have hlocal (p : E) (hp : p ∈ K) : ∃ t > 0, ∀ᶠ y in 𝓝[K] p, A y t := by
    obtain ⟨_, Ω, u, _, _, ho, hΩ, hu, hclass, him⟩ := hl p hp
    have hc := (contDiffOn_frameGraphParam e hclass.1).continuousOn.continuousAt (ho.mem_nhds hΩ)
    have hnear : ∀ᶠ w in 𝓝 (frameCoord e p), w ∈ Ω ∧ frameGraphParam e u w ∈ ball p (δ / 2) :=
      Eventually.and (ho.mem_nhds hΩ)
        (hc.preimage_mem_nhds (by rw [hu]; exact ball_mem_nhds _ (half_pos hδ)))
    obtain ⟨t, ht, ht'⟩ := Metric.mem_nhds_iff.mp hnear
    refine ⟨t/2, half_pos ht, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p (half_pos hδ)),
      mem_nhdsWithin_of_mem_nhds ((frameCoord e).continuous.continuousAt.preimage_mem_nhds
        (ball_mem_nhds (frameCoord e p) (half_pos ht)))] with x hx hxp hcoord
    have hnear' (w) (hw : w ∈ ball (frameCoord e x) (t/2)) :
        w ∈ Ω ∧ frameGraphParam e u w ∈ ball p (δ/2) :=
      ht' (mem_ball.mpr (by
        change frameCoord e x ∈ ball (frameCoord e p) (t/2) at hcoord
        linarith [mem_ball.mp hw, mem_ball.mp hcoord, dist_triangle w (frameCoord e x) (frameCoord e p)]))
    have hsub : ball (frameCoord e x) (t/2) ⊆ Ω := fun w hw ↦ (hnear' w hw).1
    have hsub' : frameGraphParam e u '' ball (frameCoord e x) (t/2) ⊆ S ∩ ball x δ := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨him (mem_image_of_mem _ (hsub hw)), mem_ball.mpr ?_⟩
      linarith [dist_triangle (frameGraphParam e u w) p x, mem_ball.mp (hnear' w hw).2,
        mem_ball.mp hxp, dist_comm x p]
    refine ⟨u, ⟨hclass.1.mono hsub, fun y hy ↦ hclass.2 y (hsub hy)⟩, ?_, hsub'⟩
    have hmem := hsub' (mem_image_of_mem _ (mem_ball_self (half_pos ht)))
    exact hi x hx ⟨hmem.1, ball_subset_ball (by linarith : δ ≤ 3 * δ) hmem.2⟩
      ⟨hS hx, mem_ball_self (by linarith)⟩ (frameCoord_graph_apply e u _)
  obtain ⟨t, ht, hsec⟩ := uniform_radius hK A hm hlocal
  refine ⟨δ, hδ, min t (δ/4), lt_min ht (by linarith), ?_, hi,
    fun p hp ↦ hm p _ _ (min_le_left ..) (hsec p hp)⟩
  linarith [min_le_right t (δ/4)]

omit [FiniteDimensional ℝ E] in
private theorem extend_graph_of_sections {δ r R : ℝ} {g : P → ℝ}
    (hr : 0 < r) (hrδ : 4 * r ≤ δ)
    (hi : ∀ p ∈ K, InjOn (frameCoord e) (S ∩ ball p (3 * δ)))
    (hl : ∀ p ∈ K, ∃ u : P → ℝ, IsClassicalShrinkerGraphOn u (ball (frameCoord e p) r) ∧
        frameGraphParam e u (frameCoord e p) = p ∧
        frameGraphParam e u '' ball (frameCoord e p) r ⊆ S ∩ ball p δ)
    (hR : 0 < R) (hg : ContDiffOn ℝ 1 g (ball z R))
    (hK : frameGraphParam e g '' ball z R ⊆ K)
    (hs : ∀ y ∈ ball z R, ‖D g y‖ ≤ quantitativeCGrad) :
    ∃ u : P → ℝ, EqOn u g (ball z R) ∧
      IsClassicalShrinkerGraphOn u (ball z (R+r)) ∧ frameGraphParam e u '' ball z (R+r) ⊆ S := by
  let F := frameGraphParam e g
  have hLip (x y) (hx : x ∈ ball z R) (hy : y ∈ ball z R) :
      dist (F x) (F y) ≤ 2 * dist x y := by
    have h := (convex_ball z R).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ (hg.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt_one) hs hy hx
    rw [Real.norm_eq_abs] at h
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_frameGraphParam_sub_le e h
  have hpatch (x : ball z R) : ∃ u : P → ℝ, IsClassicalShrinkerGraphOn u (ball x.val r) ∧
      frameGraphParam e u x.val = F x ∧ frameGraphParam e u '' ball x.val r ⊆ S ∩ ball (F x) δ := by
    have h := hl _ (hK (mem_image_of_mem _ x.property))
    rw [frameCoord_graph_apply] at h
    exact h
  choose f hc he hm using hpatch
  have hheight (u v : P → ℝ) (y : P)
      (h : frameGraphParam e u y = frameGraphParam e v y) : u y = v y := by
    have h' := congrArg (fun x ↦ ⟪x, e 2⟫_ℝ) h
    simpa [frameGraphParam, inner_add_left, real_inner_smul_left, orthonormal_iff_ite.mp e.orthonormal]
      using h'
  have hcompat (a b : ball z R) (y : P) (ha : y ∈ ball a.val r) (hb : y ∈ ball b.val r) :
      f a y = f b y := by
    have ha' := hm a (mem_image_of_mem _ ha)
    have hb' := hm b (mem_image_of_mem _ hb)
    have hdist : dist b.val a.val < 2 * r := by
      linarith [mem_ball.mp ha, mem_ball.mp hb, dist_comm y b.val, dist_triangle b.val y a.val]
    apply hheight
    apply hi _ (hK (mem_image_of_mem _ a.property))
    · exact ⟨ha'.1, ball_subset_ball (by linarith : δ ≤ 3 * δ) ha'.2⟩
    · refine ⟨hb'.1, mem_ball.mpr ?_⟩
      linarith [mem_ball.mp hb'.2, hLip b a b.property a.property,
        dist_triangle (frameGraphParam e (f b) y) (F b) (F a)]
    · rw [frameCoord_graph_apply, frameCoord_graph_apply]
  have hex (y : P) (hy : y ∈ ball z (R+r)) : ∃ x : ball z R, y ∈ ball x.val r := by
    obtain ⟨x, hyx, hx⟩ := exists_dist_lt_lt hr hR (mem_ball.mp hy)
    exact ⟨⟨x, mem_ball.mpr hx⟩, mem_ball.mpr hyx⟩
  classical
  let u (y : P) := if h : y ∈ ball z (R+r) then f (hex y h).choose y else 0
  have heq (y : P) (hy : y ∈ ball z (R+r)) (x : ball z R) (hx : y ∈ ball x.val r) :
      u y = f x y := by
    rw [show u y = _ from dite_eq_left hy]
    exact hcompat _ _ _ (hex y hy).choose_spec hx
  have hloc (y : P) (hy : y ∈ ball z (R+r)) :
      ∃ x : ball z R, y ∈ ball x.val r ∧ u =ᶠ[𝓝 y] f x := by
    obtain ⟨x, hx⟩ := hex y hy
    refine ⟨x, hx, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hy, isOpen_ball.mem_nhds hx] with w hw hw'
    exact heq w hw x hw'
  refine ⟨u, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro y hy
    let x : ball z R := ⟨y, hy⟩
    rw [heq y (ball_subset_ball (by linarith : R ≤ R+r) hy) x (mem_ball_self hr)]
    exact hheight _ _ _ (he x)
  · intro y hy
    obtain ⟨x, hx, h⟩ := hloc y hy
    exact (((hc x).1.contDiffAt (isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq h).contDiffWithinAt
  · intro y hy
    obtain ⟨x, hx, h⟩ := hloc y hy
    dsimp only
    rw [h.eq_of_nhds, (h.fderiv (𝕜 := ℝ)).fderiv_eq, h.fderiv_eq]
    exact (hc x).2 y hx
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, h⟩ := hloc y hy
    have he' : frameGraphParam e u y = frameGraphParam e (f x) y := by
      simp only [frameGraphParam, h.eq_of_nhds]
    rw [he']
    exact (hm x (mem_image_of_mem _ hx)).1

variable [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Over a compact region of smooth support, any small-slope graph extends
by a uniform positive amount. The extension is obtained from the same
support, with the same frame and the original shrinker equation. -/
public theorem exists_uniform_graph_extension
    {Z : Measure (SurfaceVarifoldPoint E)} {U₀ : Set E}
    (hK : IsCompact K) (hS : K ⊆ (surfaceVarifoldMass Z).support)
    (hpatch : ∀ p ∈ K, HasUnitSmoothShrinkerGraphAt Z U₀ p) :
    ∃ r > 0, ∀ (z : P) (R : ℝ) (g : P → ℝ), 0 < R → ContDiffOn ℝ 1 g (ball z R) →
      frameGraphParam e g '' ball z R ⊆ K →
      (∀ y ∈ ball z R, ‖D g y‖ ≤ quantitativeCGrad) →
      ∃ u : P → ℝ, EqOn u g (ball z R) ∧ IsClassicalShrinkerGraphOn u (ball z (R+r)) ∧
        frameGraphParam e u '' ball z (R+r) ⊆ (surfaceVarifoldMass Z).support := by
  let T := K ∩ closure (transversePoints e (surfaceVarifoldMass Z).support)
  have hT : IsCompact T := hK.inter_right isClosed_closure
  obtain ⟨δ, _, r, hr, hrδ, hi, hl⟩ := uniform_sections e hT (inter_subset_left.trans hS)
    (fun p hp ↦ (hpatch p hp.1).transverse_graph e hp.2)
  refine ⟨r, hr, ?_⟩
  intro z R g hR hg him hs
  apply extend_graph_of_sections e hr hrδ hi hl hR hg _ hs
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨him (mem_image_of_mem _ hy), subset_closure
    (frameGraphParam_mem_transversePoints e isOpen_ball hg (him.trans hS) hy (hs y hy))⟩

end LeanGeometry.Ilmanen1995
