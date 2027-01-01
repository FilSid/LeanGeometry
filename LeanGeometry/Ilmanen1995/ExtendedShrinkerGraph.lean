module

public import LeanGeometry.Ilmanen1995.UniformGraphExtension
public import LeanGeometry.Ilmanen1995.GraphExtensionBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Constructing the tangent graph up to the prescribed radius -/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set Metric Filter
open scoped Topology

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- A horizontal shrinker graph of any initial radius extends to the radius
used before rotation to principal coordinates. At every intermediate radius
the rough curvature estimate forces small slope and confines the image to
a fixed compact region of smooth support. -/
public theorem exists_extended_shrinker_graph (e : OrthonormalBasis (Fin 3) ℝ E)
    {Z : Measure (SurfaceVarifoldPoint E)} {U₀ : Set E} {q : E} {L k r : ℝ} {g : P → ℝ}
    (hL : 0 < L) (hk : 0 < k) (hcap : L*k ≤ 1/256) (hr : 0 < r)
    (hp : frameGraphParam e g (frameCoord e q) = q)
    (hz : D g (frameCoord e q) = 0)
    (hg : IsClassicalShrinkerGraphOn g (ball (frameCoord e q) r))
    (hi : frameGraphParam e g '' ball (frameCoord e q) r ⊆ (surfaceVarifoldMass Z).support)
    (hpatch : ∀ x ∈ (surfaceVarifoldMass Z).support ∩ ball q (8*L),
      HasUnitSmoothShrinkerGraphAt Z U₀ x)
    (hbound : ∀ (u : P → ℝ) (Ω : Set P), IsOpen Ω → ContDiffOn ℝ 2 u Ω →
      frameGraphParam e u '' Ω ⊆ (surfaceVarifoldMass Z).support →
      ∀ y ∈ Ω, dist (frameGraphParam e u y) q < 8*L →
        chartMaxNormalCurvature (frameGraphParam e u) y ≤ 2*k) :
    ∃ u : P → ℝ, frameGraphParam e u (frameCoord e q) = q ∧ D u (frameCoord e q) = 0 ∧
      IsClassicalShrinkerGraphOn u (ball (frameCoord e q) (3*L)) ∧
      frameGraphParam e u '' ball (frameCoord e q) (3*L) ⊆ (surfaceVarifoldMass Z).support := by
  let S := (surfaceVarifoldMass Z).support
  let K := S ∩ closedBall q (6 * L)
  let z := frameCoord e q
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left Measure.isClosed_support
  obtain ⟨t, ht, hext⟩ := exists_uniform_graph_extension e hK inter_subset_left
    (fun x hx ↦ hpatch x ⟨hx.1, closedBall_subset_ball (by linarith : 6 * L < 8 * L) hx.2⟩)
  let A (R : ℝ) := ∃ u : P → ℝ, frameGraphParam e u z = q ∧ D u z = 0 ∧
    IsClassicalShrinkerGraphOn u (ball z R) ∧ frameGraphParam e u '' ball z R ⊆ S
  change A (3 * L)
  by_contra hno
  have hlt (R : ℝ) (h : A R) : R < 3 * L := by
    obtain ⟨u, hu, hd, hc, him⟩ := h
    by_contra! hR
    have hsub := ball_subset_ball (x := z) hR
    exact hno ⟨u, hu, hd, ⟨hc.1.mono hsub, fun y hy ↦ hc.2 y (hsub hy)⟩,
      (image_mono hsub).trans him⟩
  have hstep (R : ℝ) (hR : 0 < R) (h : A R) : A (R+t) := by
    have hb := hlt R h
    obtain ⟨u, hu, hd, hc, him⟩ := h
    have hb' := graph_bounds_3L e hL hk hcap hb.le hc.1 hd (by
      rw [hu]
      exact hbound u _ isOpen_ball hc.1 him)
    have him' : frameGraphParam e u '' ball z R ⊆ K := by
      rintro _ ⟨y, hy, rfl⟩
      have hh := (hb' y hy).2
      rw [hu] at hh
      exact ⟨him (mem_image_of_mem _ hy), mem_closedBall.mpr hh⟩
    obtain ⟨v, hv, hvc, hvi⟩ := hext z R u hR (hc.1.of_le (by norm_num)) him'
      (fun y hy ↦ (hb' y hy).1)
    have hev : v =ᶠ[𝓝 z] u := hv.eventuallyEq_of_mem (ball_mem_nhds z hR)
    refine ⟨v, ?_, hev.fderiv_eq.trans hd, hvc, hvi⟩
    simpa only [frameGraphParam, hev.eq_of_nhds] using hu
  have hall (n : ℕ) : A (r + n * t) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact ⟨g, hp, hz, hg, hi⟩
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact hstep _ (by positivity) ih
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * L / t)
  linarith [(div_lt_iff₀ ht).mp hn, hlt _ (hall n)]

end LeanGeometry.Ilmanen1995
