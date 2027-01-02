module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform chart estimates for balls meeting a compact core

The center and radius of a merged ball may vary after the chart cores have
been fixed. A bound on the derivative over the thickened cores controls both
distances and velocities throughout the enlarged balls.
-/

namespace LeanGeometry.Ilmanen1995

open Set Metric Function
open scoped ContDiff Manifold

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H}
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On each radius-`R` ball whose smaller concentric ball meets a chart core,
the pulled-back map has the same Lipschitz and speed bound. The curve need
only be in this ball at the instant when its speed is tested. -/
public theorem exists_compact_chart_speed {m : ℕ} (e : Fin m → OpenPartialHomeomorph N P)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ,P) I ∞ (e j).symm (e j).target)
    (K : Fin m → Set P) (hK : ∀ j, IsCompact (K j)) {R : ℝ}
    (hthick : ∀ j, cthickening (2 * R) (K j) ⊆ (e j).target)
    (G : N → E) (hG : ContMDiff I 𝓘(ℝ,E) ∞ G) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (j : Fin m) (c : P) (r : ℝ), 0 < r → r < R →
      (closedBall c r ∩ K j).Nonempty →
      closedBall c R ⊆ (e j).target ∧
      (∀ z ∈ closedBall c R, ∀ w ∈ closedBall c R,
        dist (G ((e j).symm z)) (G ((e j).symm w)) ≤ C * dist z w) ∧
      ∀ γ : ℝ → P, ContDiff ℝ ∞ γ → ∀ t, γ t ∈ closedBall c R →
        ContMDiffAt 𝓘(ℝ) I ∞ ((e j).symm ∘ γ) t ∧
        ‖deriv (G ∘ (e j).symm ∘ γ) t‖ ≤ C * ‖deriv γ t‖ := by
  let f (j : Fin m) := G ∘ (e j).symm
  have hf (j) : ContDiffOn ℝ ∞ (f j) (e j).target :=
    (hG.comp_contMDiffOn (he j)).contDiffOn
  have hb (j) : ∃ b : ℝ, ∀ z ∈ cthickening (2 * R) (K j), ‖fderiv ℝ (f j) z‖ ≤ b :=
    (hK j).cthickening.exists_bound_of_continuousOn
      (((hf j).continuousOn_fderiv_of_isOpen (e j).open_target (by simp)).mono (hthick j))
  choose b hb using hb
  obtain ⟨B,hB⟩ := (finite_range b).bddAbove
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro j c r _ hrR hinter
  obtain ⟨p,hp,hpK⟩ := hinter
  have hsub : closedBall c R ⊆ cthickening (2 * R) (K j) := by
    intro z hz
    apply mem_cthickening_of_dist_le z p _ _ hpK
    rw [two_mul]
    exact (dist_triangle z c p).trans
      (add_le_add (mem_closedBall.mp hz) ((dist_comm c p).trans_le
        ((mem_closedBall.mp hp).trans hrR.le)))
  have ht := hsub.trans (hthick j)
  have hdiff (z) (hz : z ∈ closedBall c R) : DifferentiableAt ℝ (f j) z :=
    ((hf j).contDiffAt ((e j).open_target.mem_nhds (ht hz))).differentiableAt (by simp)
  have hbound (z) (hz : z ∈ closedBall c R) : ‖fderiv ℝ (f j) z‖ ≤ max 1 B :=
    (hb j z (hsub hz)).trans ((hB (mem_range_self j)).trans (le_max_right _ _))
  refine ⟨ht,?_,?_⟩
  · intro z hz w hw
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_closedBall c R).norm_image_sub_le_of_norm_fderiv_le hdiff hbound hw hz
  · intro γ hγ t ht'
    refine ⟨((he j _ (ht ht')).contMDiffAt ((e j).open_target.mem_nhds (ht ht'))).comp t
      hγ.contDiffAt.contMDiffAt,?_⟩
    have hder := (hdiff _ ht').hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable (by simp) t).hasDerivAt
    change ‖deriv (f j ∘ γ) t‖ ≤ _
    rw [hder.deriv]
    exact ((fderiv ℝ (f j) (γ t)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hbound _ ht') (norm_nonneg _))

end LeanGeometry.Ilmanen1995
