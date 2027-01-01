module

import LeanGeometry.Ilmanen1995.MovingLevelComparison
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Util.AssertNoSorry

/-! # Moving the spherical cut after the collar has been fixed -/

namespace LeanGeometryTests.IlmanenMovingLevelComparison

open LeanGeometry.Ilmanen1995 Set Topology TopologicalSpace Metric
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [BoundarylessManifold I M]
    [CompactSpace M] {w r : ℝ}
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    [TopologicalSpace N] [ChartedSpace G N] [T2Space N] {J : ModelWithCorners ℝ F G}
    {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

-- The collar uses r, while the two actual open cuts and the avoided sphere
-- use the subsequently chosen R. Derivatives are not estimated on the disks.
example (C : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (M × ℝ) N ∞) (hw : 0 < w)
    (hsource : univ ×ˢ Ioo (-w) w ⊆ C.source) (p : P) (A : N → P) (hA : Continuous A)
    (hf : ∀ x, ∀ t ∈ Ioo (-w) w, dist (A (C (x,t))) p ^ 2 - r ^ 2 = t)
    (hgap : ∃ b > 0, ∀ y ∉ C '' (univ ×ˢ Ioo (-w) w), b ≤ |dist (A y) p ^ 2 - r ^ 2|) :
    ∃ ε > 0, ∀ R : ℝ, 0 < R → |R ^ 2 - r ^ 2| < ε →
      ∀ (B : N → P) (hB : ContMDiff J 𝓘(ℝ,P) ∞ B) (disks : Set N),
      Disjoint (B '' disks) (sphere p R) →
      (∀ x, ∀ t ∈ Ioo (-w) w, C (x,t) ∉ disks → B (C (x,t)) ∈ sphere p R →
        0 < deriv (fun s ↦ dist (B (C (x,s))) p ^ 2) t) →
      (∀ y, 2 * ε ≤ |dist (A y) p ^ 2 - r ^ 2| →
        |dist (B y) p ^ 2 - dist (A y) p ^ 2| < ε) →
      let U : Opens N := ⟨A ⁻¹' ball p R,isOpen_ball.preimage hA⟩
      let V : Opens N := ⟨B ⁻¹' ball p R,isOpen_ball.preimage hB.continuous⟩
      ∃ (e : Diffeomorph J J N N ∞) (ψ : Diffeomorph J J U V ∞),
        HasSupportedHomotopy e (C '' (univ ×ˢ Icc (-(w / 2)) (w / 2))) ∧
        (∀ y ∉ C '' (univ ×ˢ Icc (-(w / 2)) (w / 2)), e y = y ∧ e.symm y = y) ∧
        (∀ x : U, (ψ x).val = e x) ∧ (∀ y : V, (ψ.symm y).val = e.symm y) ∧
        (∀ y, B (e y) ∈ ball p R ↔ A y ∈ ball p R) ∧
        (∀ y, A (e.symm y) ∈ ball p R ↔ B y ∈ ball p R) ∧
        (∀ y, B (e y) ∈ sphere p R ↔ A y ∈ sphere p R) ∧
        (∀ y, A (e.symm y) ∈ sphere p R ↔ B y ∈ sphere p R) := by
  let ρ (z : P) := dist z p ^ 2 - r ^ 2
  have hρ : ContDiff ℝ ∞ ρ := by
    simp only [ρ,dist_eq_norm]
    exact ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const
  obtain ⟨ε,hε,h⟩ := exists_supported_adjustment_moving_sublevels C hw hsource
    (f := ρ ∘ A) hf hgap
  refine ⟨ε,hε,?_⟩
  intro R hR hδ B hB disks havoid hd herr U V
  let δ := R ^ 2 - r ^ 2
  have hball (z : P) : ρ z < δ ↔ z ∈ ball p R := by
    rw [mem_ball,← sq_lt_sq₀ dist_nonneg hR.le]
    exact sub_lt_sub_iff_right _
  have hsphere (z : P) : ρ z = δ ↔ z ∈ sphere p R := by
    rw [mem_sphere,← sq_eq_sq₀ dist_nonneg hR.le]
    exact sub_left_inj
  have hg (x) (t) (ht : t ∈ Ioo (-w) w) :
      ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ ((ρ ∘ B) ∘ C) (x,t) := by
    have hs := hsource (show (x,t) ∈ univ ×ˢ Ioo (-w) w from ⟨mem_univ _,ht⟩)
    exact ((hρ.contMDiff.comp hB) _).comp _
      ((C.contMDiffOn _ hs).contMDiffAt (C.open_source.mem_nhds hs))
  have hder (x) (t) (ht : t ∈ Ioo (-w) w) (hz : ρ (B (C (x,t))) = δ) :
      0 < deriv (fun s ↦ ρ (B (C (x,s)))) t := by
    have hs := (hsphere _).mp hz
    unfold ρ
    rw [deriv_sub_const]
    exact hd x t ht (fun hy ↦ disjoint_left.mp havoid ⟨_,hy,rfl⟩ hs) hs
  obtain ⟨e,hhom,hfix,hlt,hlt',heq,heq'⟩ := h δ hδ (ρ ∘ B) hg hder
    (fun y hy ↦ by simpa only [Function.comp_apply,ρ,sub_sub_sub_cancel_right] using herr y hy)
  have hm (y) : B (e y) ∈ ball p R ↔ A y ∈ ball p R :=
    (hball _).symm.trans ((hlt y).trans (hball _))
  have hu (y : N) : y ∈ U ↔ e y ∈ V := (hm y).symm
  exact ⟨e,e.subtype hu,hhom,hfix,e.subtype_apply_coe hu,e.subtype_symm_apply_coe hu,hm,
    fun y ↦ (hball _).symm.trans ((hlt' y).trans (hball _)),
    fun y ↦ (hsphere _).symm.trans ((heq y).trans (hsphere _)),
    fun y ↦ (hsphere _).symm.trans ((heq' y).trans (hsphere _))⟩

assert_no_sorry exists_supported_adjustment_moving_sublevels
assert_no_sorry exists_diffeomorph_matching_moving_sublevels

end LeanGeometryTests.IlmanenMovingLevelComparison
