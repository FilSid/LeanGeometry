module

import LeanGeometry.Analysis.MomentSubmersionChart
import LeanGeometry.Analysis.MomentConvexChartTransport
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Util.AssertNoSorry

open LeanGeometry Filter Set Topology
open scoped ContDiff

variable {ι F Y E : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

example (α : ι → E) (μ : F × (ι → ℂ) → Y × E)
    {g : F × (ι → ℂ) → Y} {D : F × (ι → ℂ) →L[ℝ] Y}
    (hg : HasStrictFDerivAt g D 0) (hs : Function.Surjective fun x : F ↦ D (x, 0))
    (he : μ =ᶠ[𝓝 0] fun p ↦ (g p, ∑ i, ‖p.2 i‖ ^ 2 • α i))
    {W : Set (F × (ι → ℂ))} (hW : W ∈ 𝓝 0) :
    ∃ U ⊆ W, 0 ∈ U ∧ TauCeti.IsConvexChart μ U :=
  exists_isConvexChart_momentSubmersion α μ hg hs he hW

assert_no_sorry LeanGeometry.exists_isConvexChart_momentSubmersion

-- In local source coordinates and affine target coordinates, check the
-- transverse moment formula only after evaluation on Lie algebra vectors.
example {k d : ℕ} {X A : Type*} [TopologicalSpace X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (μ : X → A) (x : X) (e : OpenPartialHomeomorph X ((Fin k → ℂ) × (Fin d → ℂ)))
    (hx : x ∈ e.source) (he : e x = 0) (a : (Y × (E →L[ℝ] ℝ)) ≃ᴬ[ℝ] A) (α : Fin d → E →L[ℝ] ℝ)
    (hg : ContDiffAt ℝ ∞ (Prod.fst ∘ a.symm ∘ μ ∘ e.symm) 0)
    (hs : Function.Surjective fun y : Fin k → ℂ ↦
      fderiv ℝ (Prod.fst ∘ a.symm ∘ μ ∘ e.symm) 0 (y, 0))
    (hq : ∀ᶠ p in 𝓝 0, ∀ ξ, (a.symm (μ (e.symm p))).2 ξ = ∑ i, ‖p.2 i‖ ^ 2 * α i ξ)
    (W : Set X) (hW : W ∈ 𝓝 x) :
    ∃ U ⊆ W, x ∈ U ∧ TauCeti.IsConvexChart μ U := by
  let ν := a.symm ∘ μ ∘ e.symm
  refine exists_isConvexChart_of_openPartialHomeomorph (g := a ∘ ν) e hx ?_ ?_ W hW
  · filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp only [ν, Function.comp_apply, e.left_inv hy, a.apply_symm_apply]
  rw [he]
  intro V hV
  have hν : ν =ᶠ[𝓝 0] fun p ↦ ((Prod.fst ∘ ν) p, ∑ i, ‖p.2 i‖ ^ 2 • α i) := by
    filter_upwards [hq] with p hp
    refine Prod.ext rfl (ContinuousLinearMap.ext fun ξ ↦ ?_)
    simp only [ν, Function.comp_apply, sum_apply, smul_apply, smul_eq_mul, hp]
  obtain ⟨U, hU, h₀, hc⟩ := exists_isConvexChart_momentSubmersion α ν
    (hg.hasStrictFDerivAt_fderiv (by simp)) hs hν hV
  exact ⟨U, hU, h₀, isConvexChart_continuousAffineEquiv_comp hc a⟩

-- The constant zero-dimensional model does not require a nontrivial regular or transverse part.
example {W : Set ((Fin 0 → ℂ) × (Fin 0 → ℂ))} (hW : W ∈ 𝓝 0) :
    ∃ U ⊆ W, 0 ∈ U ∧ TauCeti.IsConvexChart
      (fun _ : (Fin 0 → ℂ) × (Fin 0 → ℂ) ↦ (0 : (Fin 0 → ℝ) × ℝ)) U := by
  refine exists_isConvexChart_momentSubmersion (fun _ ↦ (0 : ℝ)) _
    (hasStrictFDerivAt_const (0 : Fin 0 → ℝ) _) ?_ ?_ hW
  · exact fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  exact Eventually.of_forall fun _ ↦ Prod.ext rfl (by simp)
