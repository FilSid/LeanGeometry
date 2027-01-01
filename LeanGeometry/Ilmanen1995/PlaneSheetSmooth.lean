module

public import LeanGeometry.Ilmanen1995.PlaneTransverseGraphs
public import LeanGeometry.Ilmanen1995.PlaneGraphDensity
import all LeanGeometry.Ilmanen1995.PlaneTransverseGraphs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Smoothness of the continued graph

At each point the projection is a smooth local coordinate map on the
original sheet. Its inverse agrees with the extended graph in a neighborhood.
-/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set Filter
open scoped ContDiff Topology

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {Z : Measure (SurfaceVarifoldPoint E)} {B : Set E}
    {e : Fin 2 → E} {F : P → E} {Ω : Set P}

/-- Recover all derivatives on the entire patch from smoothness of the
sheet, without an assertion about the graph off its stated open domain. -/
public theorem IsPlaneShrinkerGraphOn.smooth_on_sheet
    (hg : IsPlaneShrinkerGraphOn e F Ω) (ho : IsOpen Ω)
    (hi : F '' Ω ⊆ (surfaceVarifoldMass Z).support)
    (hs : ∀ y ∈ Ω, ‖D F y - planeLift e‖ ≤ quantitativeCGrad)
    (hpatch : ∀ y ∈ Ω, HasUnitSmoothShrinkerGraphAt Z B (F y)) :
    ContDiffOn ℝ ∞ F Ω := by
  intro x hx
  obtain ⟨W, π, V, G, _, h, hp, _, _, _, _, hG, _⟩ := hpatch x hx
  have ht := hg.mem_transverse e ho hi hx ((hg.differential_le ho hx (hs x hx)).trans (by norm_num))
  have hj := injective_planeCoords_comp_of_closure e h hp (subset_closure ht)
  let a := π (F x)
  let ψ := planeCoords e ∘ G
  let L : P ≃L[ℝ] P := LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective ((planeCoords e).comp (D G a)).toLinearMap
      ⟨hj, LinearMap.injective_iff_surjective.mp hj⟩)
  have hGa : ContDiffAt ℝ ∞ G a := hG.contDiffAt (h.2.1.mem_nhds (h.regular.1 _ hp).1)
  have hψ : ContDiffAt ℝ ∞ ψ a := (planeCoords e).contDiff.contDiffAt.comp a hGa
  have hf : HasFDerivAt ψ (L : P →L[ℝ] P) a :=
    (planeCoords e).hasFDerivAt.comp a (hGa.differentiableAt (by simp)).hasFDerivAt
  let φ := hψ.localInverse hf (by simp)
  have he : ψ a = x := by
    change planeCoords e (G (π (F x))) = x
    rw [(h.regular.1 _ hp).2]
    exact hg.2.2.1 x hx
  have hφ : ContDiffAt ℝ ∞ φ x := he ▸ hψ.to_localInverse hf (by simp)
  have hφx : φ x = a := by
    conv_lhs => rw [← he]
    exact hψ.localInverse_apply_image hf (by simp)
  have hF : ContinuousAt F x := hg.2.1.continuousOn.continuousAt (ho.mem_nhds hx)
  have hloc : ∀ᶠ y in 𝓝 a, φ (ψ y) = y :=
    (hψ.hasStrictFDerivAt hf (by simp)).eventually_left_inverse
  have heq : F =ᶠ[𝓝 x] G ∘ φ := by
    filter_upwards [ho.mem_nhds hx, hF.preimage_mem_nhds (h.1.mem_nhds hp.2),
      (π.continuous.continuousAt.comp hF).eventually hloc] with y hy hy' hy''
    have hyG : G (π (F y)) = F y := (h.regular.1 _ ⟨hi (mem_image_of_mem _ hy), hy'⟩).2
    change φ (planeCoords e (G (π (F y)))) = π (F y) at hy''
    rw [hyG, hg.2.2.1 y hy] at hy''
    rw [comp_apply, hy'', hyG]
  have hGa' : ContDiffAt ℝ ∞ G (φ x) := hφx.symm ▸ hGa
  exact ((hGa'.comp x hφ).congr_of_eventuallyEq heq).contDiffWithinAt

end LeanGeometry.Ilmanen1995
