module

public import LeanGeometry.Ilmanen1995.CylinderMCF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! # No differentiable continuation through the collapsing cylinder -/

noncomputable section
namespace LeanGeometry.Ilmanen1995.ShrinkingCylinder

open MeasureTheory Set Function Filter Metric Topology
open scoped Manifold ContDiff Topology
local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "IP" => 𝓘(ℝ, P)
local notation "IE" => 𝓘(ℝ, E)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- Even a single differentiable path following arbitrary points of the
shrinking cylinders cannot pass through the terminal time. -/
public theorem no_path {γ : ℝ → E}
    (h : ∀ t ∈ Ico (0:ℝ) 1, γ t ∈ cylinder (radius t)) :
    ¬ DifferentiableOn ℝ γ (Icc (0:ℝ) 1) := by
  intro hd
  let f := fun t ↦ γ t 0
  let g := fun t ↦ γ t 1
  have hf : DifferentiableOn ℝ f (Icc (0:ℝ) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiable.comp_differentiableOn hd
  have hg : DifferentiableOn ℝ g (Icc (0:ℝ) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiable.comp_differentiableOn hd
  have he : EqOn (fun t ↦ f t ^ 2 + g t ^ 2) (fun t ↦ 2 * (1 - t)) (Ico (0:ℝ) 1) := by
    intro t ht
    exact (show f t ^ 2 + g t ^ 2 = radius t ^ 2 from h t ht).trans
      (Real.sq_sqrt (by linarith [ht.2]))
  have he' := he.of_subset_closure
    ((hf.continuousOn.pow 2).add (hg.continuousOn.pow 2))
    (by fun_prop) Ico_subset_Icc_self (by rw [closure_Ico zero_ne_one])
  have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hz := he' ht
  have hz₁ : f 1 = 0 := by nlinarith [sq_nonneg (g 1)]
  have hz₂ : g 1 = 0 := by nlinarith [sq_nonneg (f 1)]
  have hsum := ((hf 1 ht).hasDerivWithinAt.pow 2).add ((hg 1 ht).hasDerivWithinAt.pow 2)
  have hlin : HasDerivWithinAt (fun t : ℝ ↦ 2 * (1 - t)) (-2) (Icc 0 1) 1 := by
    simpa using (((hasDerivAt_id' (1:ℝ)).const_sub 1).const_mul 2).hasDerivWithinAt
      (s := Icc 0 1)
  have hu := uniqueDiffOn_Icc_zero_one 1 ht
  have hbad := (hsum.derivWithin hu).symm.trans
    ((hlin.congr_of_mem he' ht).derivWithin hu)
  norm_num [hz₁, hz₂] at hbad

public theorem no_extension :
    ¬ ∃ G : ℝ × M → E, EqOn G flow (Ico (0:ℝ) 1 ×ˢ univ) ∧
      ContMDiffOn ((IR).prod IP) IE ∞ G (Icc (0:ℝ) 1 ×ˢ univ) := by
  rintro ⟨G, he, hd⟩
  have hg : ContMDiffOn IR IE ∞ (fun t ↦ G (t,base)) (Icc (0:ℝ) 1) :=
    hd.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun _ ht ↦ ⟨ht, mem_univ _⟩)
  refine no_path (γ := fun t ↦ G (t,base)) ?_
    (hg.contDiffOn.differentiableOn (by simp))
  intro t ht
  rw [he (show (t,base) ∈ Ico (0:ℝ) 1 ×ˢ univ from ⟨ht,mem_univ _⟩),
    ← range_slice (radius_pos ht.2)]
  exact ⟨base, rfl⟩

end LeanGeometry.Ilmanen1995.ShrinkingCylinder
