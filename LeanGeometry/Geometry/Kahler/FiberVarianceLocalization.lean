module

public import LeanGeometry.Geometry.Kahler.FiberVarianceCoordinates
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Localizing the weighted complex Laplacian

A compactly supported test in a chart extends by zero to a global smooth
test. The operator is determined by the chart germ, so it can be tested
using the original local function and vanishes off the transported support.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Set IsManifold
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

/-- A smooth chart test with compact support in the target extends by zero
to a smooth manifold test with the same germ throughout the chart target. -/
theorem exists_chart_test [T2Space X] (e : Chart n X) {φ : V → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ e.val.target) :
    ∃ u : FunC,
      (∀ z ∈ e.val.target, (u : X → ℂ) ∘ e.val.symm =ᶠ[𝓝 z] φ) ∧
      (∀ x ∉ e.val.symm '' tsupport φ, (u : X → ℂ) =ᶠ[𝓝 x] 0) := by
  let u : X → ℂ := e.val.source.indicator (φ ∘ e.val)
  have hk : IsCompact (e.val.symm '' tsupport φ) :=
    hc.isCompact.image_of_continuousOn (e.val.continuousOn_symm.mono hs)
  have hzero (x : X) (hx : x ∉ e.val.symm '' tsupport φ) : u x = 0 := by
    by_cases he : x ∈ e.val.source
    · change e.val.source.indicator (φ ∘ e.val) x = 0
      rw [indicator_of_mem he, Function.comp_apply]
      by_contra hn
      have hφsupp : e.val x ∈ Function.support φ := hn
      exact hx ⟨e.val x, subset_closure hφsupp, e.val.left_inv he⟩
    · exact indicator_of_notMem he _
  have hg (x : X) (hx : x ∉ e.val.symm '' tsupport φ) : u =ᶠ[𝓝 x] 0 :=
    (hk.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy ↦ hzero y hy
  have hu : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ u := by
    intro x
    by_cases hx : x ∈ e.val.source
    · let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
      have hchart := contMDiffAt_of_mem_maximalAtlas
        (subset_maximalAtlas (I := 𝓘(ℝ, V)) (n := ∞) e.property) hx
      have hφ' : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ φ (e.val x) :=
        contMDiffAt_iff_contDiffAt.mpr hφ.contDiffAt
      apply (hφ'.comp x hchart).congr_of_eventuallyEq
      exact (e.val.open_source.eventually_mem hx).mono fun y hy ↦ indicator_of_mem hy _
    · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      apply hg x
      rintro ⟨z, hz, rfl⟩
      exact hx (e.val.map_target (hs hz))
  refine ⟨⟨u, hu⟩, ?_, hg⟩
  intro z hz
  filter_upwards [e.val.open_target.eventually_mem hz] with y hy
  change e.val.source.indicator (φ ∘ e.val) (e.val.symm y) = φ y
  rw [indicator_of_mem (e.val.map_target hy), Function.comp_apply, e.val.right_inv hy]

private theorem barCoeffs_congr_nhds {φ ψ : V → ℂ} {z : V} (h : φ =ᶠ[𝓝 z] ψ) :
    barCoeffs φ z = barCoeffs ψ z := by
  funext i
  simp only [barCoeffs, wirtingerBar, h.fderiv_eq (𝕜 := ℝ)]

namespace IsPositiveForm

variable {w : ↥(closedForms n X)}

/-- The chart formula for the weighted Laplacian evaluated on any
representative of the test's germ in that chart. -/
theorem fiberLaplacian_apply_of_eventuallyEq (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (u : FunC) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) {φ : V → ℂ}
    (h : (u : X → ℂ) ∘ e.val.symm =ᶠ[𝓝 z] φ) :
    hw.fiberLaplacian Ω u (e.val.symm z) =
      -(((metricMatrix w e z)⁻¹ * complexLeviMatrix φ z).trace +
        holomorphicPart (fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) z)
          ((metricMatrix w e z)⁻¹ *ᵥ barCoeffs φ z)) := by
  have hb : barCoeffs (u ∘ e.val.symm) =ᶠ[𝓝 z] barCoeffs φ :=
    h.eventuallyEq_nhds.mono fun _ hy ↦ barCoeffs_congr_nhds hy
  have hL : complexLeviMatrix (u ∘ e.val.symm) z = complexLeviMatrix φ z := by
    ext i j
    simp only [complexLeviMatrix, of_apply, wirtinger, hb.fderiv_eq (𝕜 := ℝ)]
  rw [hw.fiberLaplacian_apply Ω u e hz, hw.fiberDivergence_barGradient Ω u e hz, hL,
    chartBarGradient, hb.self_of_nhds]

/-- A test which vanishes in a neighborhood has zero weighted Laplacian there. -/
theorem fiberLaplacian_eq_zero_of_eventuallyEq_zero (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) {u : FunC} {x : X} (h : (u : X → ℂ) =ᶠ[𝓝 x] 0) :
    hw.fiberLaplacian Ω u x = 0 := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source V x
  have hz : e.val x ∈ e.val.target := e.val.map_source hx
  have ht := (e.val.continuousAt_symm hz).tendsto
  rw [e.val.left_inv hx] at ht
  have he : (u : X → ℂ) ∘ e.val.symm =ᶠ[𝓝 (e.val x)] (0 : V → ℂ) := h.comp_tendsto ht
  have hF := hw.fiberLaplacian_apply_of_eventuallyEq Ω u e hz he
  rw [e.val.left_inv hx] at hF
  have hb : barCoeffs (0 : V → ℂ) = 0 := by
    funext y i
    simp [barCoeffs, wirtingerBar]
  have hL : complexLeviMatrix (0 : V → ℂ) (e.val x) = 0 := by
    ext i j
    simp [complexLeviMatrix, hb, wirtinger]
  simpa [hL, hb] using hF

end IsPositiveForm
end LeanGeometry.Kahler
