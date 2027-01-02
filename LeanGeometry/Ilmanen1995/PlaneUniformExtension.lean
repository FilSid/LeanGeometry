module

public import LeanGeometry.Ilmanen1995.PlaneTransverseGraphs
import all LeanGeometry.Ilmanen1995.UniformGraphExtension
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
    (e : Fin 2 → E) {S K : Set E} {z : P}

private theorem uniform_sections (hK : IsCompact K) (hS : K ⊆ S)
    (hl : ∀ p ∈ K, ∃ (B : Set E) (Ω : Set P) (u : P → E),
      B ∈ 𝓝 p ∧ InjOn (planeCoords e) (S ∩ B) ∧
      IsOpen Ω ∧ planeCoords e p ∈ Ω ∧ u (planeCoords e p) = p ∧
      IsPlaneShrinkerGraphOn e u Ω ∧ u '' Ω ⊆ S) :
    ∃ δ > 0, ∃ r > 0, 4 * r ≤ δ ∧
      (∀ p ∈ K, InjOn (planeCoords e) (S ∩ ball p (3 * δ))) ∧
      ∀ p ∈ K, ∃ u : P → E, IsPlaneShrinkerGraphOn e u (ball (planeCoords e p) r) ∧
        u (planeCoords e p) = p ∧
        u '' ball (planeCoords e p) r ⊆ S ∩ ball p δ := by
  have hi : ∃ δ > 0, ∀ p ∈ K, InjOn (planeCoords e) (S ∩ ball p (3 * δ)) := by
    refine uniform_radius hK (fun p δ ↦ InjOn (planeCoords e) (S ∩ ball p (3 * δ))) ?_ ?_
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
  let A (p : E) (r : ℝ) := ∃ u : P → E, IsPlaneShrinkerGraphOn e u (ball (planeCoords e p) r) ∧
    u (planeCoords e p) = p ∧
    u '' ball (planeCoords e p) r ⊆ S ∩ ball p δ
  have hm (x : E) (r t : ℝ) (hrt : r ≤ t) (h : A x t) : A x r := by
    obtain ⟨u, hu, hx, hs⟩ := h
    have hsub := ball_subset_ball (x := planeCoords e x) hrt
    exact ⟨u, hu.mono hsub, hx, (image_mono hsub).trans hs⟩
  have hlocal (p : E) (hp : p ∈ K) : ∃ t > 0, ∀ᶠ y in 𝓝[K] p, A y t := by
    obtain ⟨_, Ω, u, _, _, ho, hΩ, hu, hclass, him⟩ := hl p hp
    have hc := hclass.2.1.continuousOn.continuousAt (ho.mem_nhds hΩ)
    have hnear : ∀ᶠ w in 𝓝 (planeCoords e p), w ∈ Ω ∧ u w ∈ ball p (δ / 2) :=
      Eventually.and (ho.mem_nhds hΩ)
        (hc.preimage_mem_nhds (by rw [hu]; exact ball_mem_nhds _ (half_pos hδ)))
    obtain ⟨t, ht, ht'⟩ := Metric.mem_nhds_iff.mp hnear
    refine ⟨t/2, half_pos ht, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p (half_pos hδ)),
      mem_nhdsWithin_of_mem_nhds ((planeCoords e).continuous.continuousAt.preimage_mem_nhds
        (ball_mem_nhds (planeCoords e p) (half_pos ht)))] with x hx hxp hcoord
    have hnear' (w) (hw : w ∈ ball (planeCoords e x) (t/2)) :
        w ∈ Ω ∧ u w ∈ ball p (δ/2) :=
      ht' (mem_ball.mpr (by
        change planeCoords e x ∈ ball (planeCoords e p) (t/2) at hcoord
        linarith [mem_ball.mp hw, mem_ball.mp hcoord, dist_triangle w (planeCoords e x) (planeCoords e p)]))
    have hsub : ball (planeCoords e x) (t/2) ⊆ Ω := fun w hw ↦ (hnear' w hw).1
    have hsub' : u '' ball (planeCoords e x) (t/2) ⊆ S ∩ ball x δ := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨him (mem_image_of_mem _ (hsub hw)), mem_ball.mpr ?_⟩
      linarith [dist_triangle (u w) p x, mem_ball.mp (hnear' w hw).2,
        mem_ball.mp hxp, dist_comm x p]
    refine ⟨u, hclass.mono hsub, ?_, hsub'⟩
    have hmem := hsub' (mem_image_of_mem _ (mem_ball_self (half_pos ht)))
    exact hi x hx ⟨hmem.1, ball_subset_ball (by linarith : δ ≤ 3 * δ) hmem.2⟩
      ⟨hS hx, mem_ball_self (by linarith)⟩ (hclass.2.2.1 _ (hsub (mem_ball_self (half_pos ht))))
  obtain ⟨t, ht, hsec⟩ := uniform_radius hK A hm hlocal
  refine ⟨δ, hδ, min t (δ/4), lt_min ht (by linarith), ?_, hi,
    fun p hp ↦ hm p _ _ (min_le_left ..) (hsec p hp)⟩
  linarith [min_le_right t (δ/4)]

private theorem extend_graph_of_sections {δ r R : ℝ} {g : P → E}
    (hr : 0 < r) (hrδ : 4 * r ≤ δ)
    (hi : ∀ p ∈ K, InjOn (planeCoords e) (S ∩ ball p (3 * δ)))
    (hl : ∀ p ∈ K, ∃ u : P → E, IsPlaneShrinkerGraphOn e u (ball (planeCoords e p) r) ∧
        u (planeCoords e p) = p ∧
        u '' ball (planeCoords e p) r ⊆ S ∩ ball p δ)
    (hR : 0 < R) (hg : IsPlaneShrinkerGraphOn e g (ball z R))
    (hK : g '' ball z R ⊆ K)
    (hs : ∀ y ∈ ball z R, ‖D g y‖ ≤ 2) :
    ∃ u : P → E, EqOn u g (ball z R) ∧
      IsPlaneShrinkerGraphOn e u (ball z (R+r)) ∧ u '' ball z (R+r) ⊆ S := by
  let F := g
  have hLip (x y) (hx : x ∈ ball z R) (hy : y ∈ ball z R) :
      dist (F x) (F y) ≤ 2 * dist x y := by
    have h := (convex_ball z R).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ (hg.2.1.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num)) hs hy hx
    rw [dist_eq_norm, dist_eq_norm]
    exact h
  have hpatch (x : ball z R) : ∃ u : P → E, IsPlaneShrinkerGraphOn e u (ball x.val r) ∧
      u x.val = F x ∧ u '' ball x.val r ⊆ S ∩ ball (F x) δ := by
    have h := hl _ (hK (mem_image_of_mem _ x.property))
    rw [hg.2.2.1 _ x.property] at h
    exact h
  choose f hc he hm using hpatch
  have hcompat (a b : ball z R) (y : P) (ha : y ∈ ball a.val r) (hb : y ∈ ball b.val r) :
      f a y = f b y := by
    have ha' := hm a (mem_image_of_mem _ ha)
    have hb' := hm b (mem_image_of_mem _ hb)
    have hdist : dist b.val a.val < 2 * r := by
      linarith [mem_ball.mp ha, mem_ball.mp hb, dist_comm y b.val, dist_triangle b.val y a.val]
    apply hi _ (hK (mem_image_of_mem _ a.property))
    · exact ⟨ha'.1, ball_subset_ball (by linarith : δ ≤ 3 * δ) ha'.2⟩
    · refine ⟨hb'.1, mem_ball.mpr ?_⟩
      linarith [mem_ball.mp hb'.2, hLip b a b.property a.property,
        dist_triangle ((f b) y) (F b) (F a)]
    · rw [(hc a).2.2.1 _ ha, (hc b).2.2.1 _ hb]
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
  refine ⟨u, ?_, ⟨hg.1, ?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    let x : ball z R := ⟨y, hy⟩
    rw [heq y (ball_subset_ball (by linarith : R ≤ R+r) hy) x (mem_ball_self hr)]
    exact he x
  · intro y hy
    obtain ⟨x, hx, h⟩ := hloc y hy
    exact (((hc x).2.1.contDiffAt (isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq h).contDiffWithinAt
  · intro y hy
    obtain ⟨x, hx, h⟩ := hloc y hy
    rw [h.eq_of_nhds]
    exact (hc x).2.2.1 _ hx
  · intro y hy
    obtain ⟨x, hx, h⟩ := hloc y hy
    have he' := (hc x).2.2.2 _ hx
    unfold chartShrinkerResidual chartNormalPosition at he' ⊢
    rw [chartMeanCurvatureVector_congr_of_eventuallyEq h]
    simp only [h.fderiv_eq, h.eq_of_nhds]
    exact he'
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, h⟩ := hloc y hy
    rw [h.eq_of_nhds]
    exact (hm x (mem_image_of_mem _ hx)).1

variable [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Over a compact region of smooth support, any small-slope graph extends
by a uniform positive amount. The extension is obtained from the same
support, with the same frame and the original shrinker equation. -/
public theorem exists_uniform_plane_graph_extension (he : Orthonormal ℝ e)
    {Z : Measure (SurfaceVarifoldPoint E)} {U₀ : Set E}
    (hK : IsCompact K) (hS : K ⊆ (surfaceVarifoldMass Z).support)
    (hpatch : ∀ p ∈ K, HasUnitSmoothShrinkerGraphAt Z U₀ p) :
    ∃ r > 0, ∀ (z : P) (R : ℝ) (g : P → E), 0 < R → IsPlaneShrinkerGraphOn e g (ball z R) →
      g '' ball z R ⊆ K →
      (∀ y ∈ ball z R, ‖D g y‖ ≤ 2) →
      ∃ u : P → E, EqOn u g (ball z R) ∧ IsPlaneShrinkerGraphOn e u (ball z (R+r)) ∧
        u '' ball z (R+r) ⊆ (surfaceVarifoldMass Z).support := by
  let T := K ∩ closure (planeTransversePoints e (surfaceVarifoldMass Z).support)
  have hT : IsCompact T := hK.inter_right isClosed_closure
  obtain ⟨δ, _, r, hr, hrδ, hi, hl⟩ := uniform_sections e hT (inter_subset_left.trans hS)
    (fun p hp ↦ (hpatch p hp.1).transverse_plane_graph e he hp.2)
  refine ⟨r, hr, ?_⟩
  intro z R g hR hg him hs
  apply extend_graph_of_sections e hr hrδ hi hl hR hg _ hs
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨him (mem_image_of_mem _ hy), subset_closure
    (hg.mem_transverse e isOpen_ball (him.trans hS) hy (hs y hy))⟩

end LeanGeometry.Ilmanen1995
