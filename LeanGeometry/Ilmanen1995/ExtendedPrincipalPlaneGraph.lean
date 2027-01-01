module

public import LeanGeometry.Ilmanen1995.PrincipalPlaneGraph
public import LeanGeometry.Ilmanen1995.PlaneUniformExtension
import LeanGeometry.Ilmanen1995.PlaneGraphBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A principal-plane shrinker graph at a prescribed scale

The initial tangent coordinates are kept throughout the extension. On the
compact part of a regular sheet over the curvature window, transversality
provides a uniform positive increment whenever the desired radius has
not yet been attained.
-/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set Metric Filter Topology
local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "a₁" => ((1, 0) : P)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {Z : Measure (SurfaceVarifoldPoint E)} {U : Set E} {q : E}

/-- At any point with controlled intrinsic curvature nearby, there is a
horizontal graph of radius `3*L`. The first direction maximizes normal
curvature at the center. The statement also allows curvature zero. -/
public theorem HasUnitSmoothShrinkerGraphAt.exists_extended_principal_plane_graph
    (hx : HasUnitSmoothShrinkerGraphAt Z U q) {L k : ℝ}
    (hL : 0 < L) (hk : 0 < k) (hcap : L * k ≤ 1/256)
    (hpatch : ∀ x ∈ (surfaceVarifoldMass Z).support ∩ ball q (8*L),
      HasUnitSmoothShrinkerGraphAt Z U x)
    (hbound : ∀ x ∈ (surfaceVarifoldMass Z).support ∩ ball q (8*L),
      supportMaxNormalCurvature (surfaceVarifoldMass Z).support x ≤ 2*k) :
    ∃ (e : Fin 2 → E) (F : P → E),
      let z := planeCoords e q
      let Ω := ball z (3*L)
      F z = q ∧ D F z = planeLift e ∧ IsPlaneShrinkerGraphOn e F Ω ∧
      F '' Ω ⊆ (surfaceVarifoldMass Z).support ∧
      ‖D (D F) z a₁ a₁‖ = supportMaxNormalCurvature (surfaceVarifoldMass Z).support q ∧
      ∀ y ∈ Ω, ‖D F y - planeLift e‖ ≤ quantitativeCGrad ∧
        dist (F y) q ≤ 6*L ∧ ‖D (D F) y‖ ≤ 8*k := by
  obtain ⟨e, G, r, hr, hp, hd, hg, hi, hm⟩ := hx.exists_principal_plane_graph
  let S := (surfaceVarifoldMass Z).support
  let K := S ∩ closedBall q (6*L)
  let z := planeCoords e q
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left Measure.isClosed_support
  obtain ⟨t, ht, hext⟩ := exists_uniform_plane_graph_extension e hg.1 hK inter_subset_left
    (fun x hx ↦ hpatch x ⟨hx.1, closedBall_subset_ball (by linarith : 6*L < 8*L) hx.2⟩)
  have hfull {R : ℝ} {F : P → E} (hR : R ≤ 3*L) (hf : F z = q) (hd : D F z = planeLift e)
      (hF : IsPlaneShrinkerGraphOn e F (ball z R)) (him : F '' ball z R ⊆ S) :
      ∀ y ∈ ball z R, ‖D F y - planeLift e‖ ≤ quantitativeCGrad ∧
        dist (F y) q ≤ 6*L ∧ ‖D (D F) y‖ ≤ 8*k := by
    have hc (y) (hy : y ∈ ball z R) (hdist : dist (F y) (F z) < 8*L) :
        chartMaxNormalCurvature F y ≤ 2*k := by
      rw [hf] at hdist
      have hmem : F y ∈ S ∩ ball q (8*L) := ⟨him (mem_image_of_mem _ hy), mem_ball.mpr hdist⟩
      rw [(hpatch _ hmem).chartMaxNormalCurvature_eq
        (hF.2.1.contDiffAt (isOpen_ball.mem_nhds hy)) (hF.injective_fderiv isOpen_ball hy)
        ((isOpen_ball.eventually_mem hy).mono fun _ hw ↦ him (mem_image_of_mem _ hw))]
      exact hbound _ hmem
    have hh := plane_graph_bounds_3L hL hk hcap hR hF hd hc
    rwa [hf] at hh
  let A (R : ℝ) := ∃ F : P → E, F =ᶠ[𝓝 z] G ∧
    IsPlaneShrinkerGraphOn e F (ball z R) ∧ F '' ball z R ⊆ S
  have hex : A (3*L) := by
    by_contra hno
    have hlt (R : ℝ) (h : A R) : R < 3*L := by
      obtain ⟨F, he, hF, him⟩ := h
      by_contra! hR
      exact hno ⟨F, he, hF.mono (ball_subset_ball hR),
        (image_mono (ball_subset_ball hR)).trans him⟩
    have hstep (R : ℝ) (hR : 0 < R) (h : A R) : A (R+t) := by
      have hb := hlt R h
      obtain ⟨F, he, hF, him⟩ := h
      have hb' := hfull hb.le (he.eq_of_nhds.trans hp) (he.fderiv_eq.trans hd) hF him
      have him' : F '' ball z R ⊆ K := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨him (mem_image_of_mem _ hy), mem_closedBall.mpr (hb' y hy).2.1⟩
      have hLip (y) (hy : y ∈ ball z R) : ‖D F y‖ ≤ 2 := by
        have hnorm : ‖planeLift e‖ ≤ 3/2 :=
          (planeLift e).opNorm_le_bound (by norm_num) (norm_planeLift_le_three_halves hg.1)
        linarith only [norm_sub_norm_le (D F y) (planeLift e), hnorm, (hb' y hy).1,
          quantitativeCGrad_bounds.2]
      obtain ⟨F', he', hF', him''⟩ := hext z R F hR hF him' hLip
      exact ⟨F', (he'.eventuallyEq_of_mem (ball_mem_nhds z hR)).trans he, hF', him''⟩
    have hall (n : ℕ) : A (r + n * t) := by
      induction n with
      | zero =>
        rw [Nat.cast_zero, zero_mul, add_zero]
        exact ⟨G, EventuallyEq.rfl, hg, hi⟩
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        exact hstep _ (by positivity) ih
    obtain ⟨n, hn⟩ := exists_nat_gt (3*L/t)
    linarith [(div_lt_iff₀ ht).mp hn, hlt _ (hall n)]
  obtain ⟨F, he, hF, him⟩ := hex
  have hf := he.eq_of_nhds.trans hp
  have hd' := he.fderiv_eq.trans hd
  refine ⟨e, F, hf, hd', hF, him, ?_, hfull le_rfl hf hd' hF him⟩
  rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq]
  exact hm

end LeanGeometry.Ilmanen1995
