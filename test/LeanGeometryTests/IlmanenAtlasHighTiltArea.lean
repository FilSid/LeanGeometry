module

import LeanGeometry.Ilmanen1995.AtlasHighTiltArea
import LeanGeometry.Ilmanen1995.AtlasGenusLimitPlaneRetraction
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith

/-! # High and low tilt on the same atlas diagonal -/

namespace LeanGeometryTests.IlmanenAtlasHighTiltArea

open Filter Function Set MeasureTheory Topology LeanGeometry.Ilmanen1995
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

-- Neither the spatial boundary nor the tilt cutoff has to be removed.
example (i : D.atlas.ι) {x : E} (hx : x ∈ D.atlas.D i ∩ D.atlas.U i)
    {P : SurfacePlane E} (htan : HasStrongSurfaceTangent (D.atlas.D i) x P)
    (e : Fin 2 → E) {δ b : ℝ} (hδ : 0 < δ) (hb : gaussTiltScore e δ P.val < b) :
    ∃ r > 0, Tendsto (fun k ↦ (S (D.diag k)).area
      (D.compSet i k ∩ (S (D.diag k)).position ⁻¹' Metric.closedBall x r ∩
        {z | b ≤ (S (D.diag k)).gaussTilt e δ z})) atTop (𝓝 0) := by
  obtain ⟨ρ, hρ, _, h⟩ := D.exists_tendsto_highTilt_area i hx htan e hδ hb
  exact ⟨ρ / 2, half_pos hρ, h _ (isCompact_closedBall _ _)
    (Metric.closedBall_subset_ball (half_lt_self hρ))⟩

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]

-- Both area estimates hold simultaneously for the frame returned by the
-- normal retraction theorem and the same chart component at index k.
example (Λ : Measure E) [Λ.Regular]
    (hΛ : VagueMeasureTendsto (fun k ↦ (S (D.diag k)).curvatureEnergyMeasure) atTop Λ)
    (y₀ : D.atlas.manifold) (i : D.atlas.ι) (hy : y₀ ∈ range (D.atlas.ιMap i))
    (hsmall : Λ {D.atlas.immersion y₀} < ENNReal.ofReal (1 / 4)) :
    let x₀ := D.atlas.immersion y₀
    ∃ e : Fin 2 → E, Orthonormal ℝ e ∧ ∃ R > 0, ∀ r ∈ Ioc (0 : ℝ) R, ∀ η > 0,
      ∀ᶠ k in atTop,
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.pi * (r / 4) ^ 2) ≤
          (S (D.diag k)).area
            (D.compSet i k ∩ (S (D.diag k)).position ⁻¹' Metric.ball x₀ (r / 4) ∩
              {z | (S (D.diag k)).gaussTilt e (1 / 256) z < 1 / 128}) ∧
        (S (D.diag k)).area
          (D.compSet i k ∩ (S (D.diag k)).position ⁻¹' Metric.ball x₀ (2 * r) ∩
            {z | 1 / 128 ≤ (S (D.diag k)).gaussTilt e (1 / 256) z}) ≤ ENNReal.ofReal η := by
  intro x₀
  obtain ⟨U, t, p, T, e, P, _, _, _, ρ, _, hU, hyU, ht, hxt, _, hp, hleft, _,
    he, hspan, hproj, _, _, hρ, _, hyW, _, _, _, _, hderiv, _, _, _, _, _, _, _, _, _, _,
    _, hunif⟩ := exists_limit_plane_and_normalRetraction_patch D Λ hΛ y₀ i hy hsmall
  have hs : ContDiffOn ℝ ∞ (D.atlas.immersion ∘ p) t :=
    (D.atlas.contMDiff_immersion.comp_contMDiffOn hp).contDiffOn
  have hd : HasFDerivAt (D.atlas.immersion ∘ p)
      (Submodule.span ℝ (range e)).starProjection x₀ := by
    rw [hspan, hproj, ← hderiv]
    exact ((hs.contDiffAt (ht.mem_nhds hxt)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨σ, hσ, hhigh⟩ := D.exists_highTilt_area_radius i hy e he
    (r_ret := p) ((hU.eventually_mem hyU).mono hleft) hd
  refine ⟨e, he, min ρ (σ / 4), lt_min hρ (by linarith), ?_⟩
  intro r hr η hη
  have hrρ := hr.2.trans (min_le_left _ _)
  have hrσ := hr.2.trans (min_le_right _ _)
  exact (hunif y₀ hyW r ⟨hr.1, hrρ⟩).2.2.2.1.and
    (hhigh x₀ r (Metric.closedBall_subset_ball (by linarith)) η hη)

-- At a prescribed cutoff, both area estimates hold for the same frame on a neighborhood
-- of the center. The low-tilt points also have the required ambient operator bound.
example (Λ : Measure E) [Λ.Regular]
    (hΛ : VagueMeasureTendsto (fun k ↦ (S (D.diag k)).curvatureEnergyMeasure) atTop Λ)
    (y₀ : D.atlas.manifold) (i : D.atlas.ι) (hy : y₀ ∈ range (D.atlas.ιMap i))
    (hsmall : Λ {D.atlas.immersion y₀} < ENNReal.ofReal (1 / 4)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (e : Fin 2 → E) (T : SurfacePlane E), Orthonormal ℝ e ∧ (∀ j, T.val (e j) = e j) ∧
      ∃ U : Set D.atlas.manifold, IsOpen U ∧ y₀ ∈ U ∧ ∃ R > 0,
        ∀ y ∈ U, ∀ r ∈ Ioc (0 : ℝ) R, ∀ η > 0, ∀ᶠ k in atTop,
          let X := S (D.diag k)
          let x := D.atlas.immersion y
          ENNReal.ofReal ((1 / 2 : ℝ) * Real.pi * (r / 4) ^ 2) ≤
            X.area (D.compSet i k ∩ X.position ⁻¹' Metric.ball x (r / 4) ∩
              {z | X.gaussTilt e (1 / 256) z < τ ∧
                ‖(X.tangentPlane z).val - T.val‖ < Real.sqrt (τ ^ 2 + 2 * (1 / 256) * τ)}) ∧
          X.area (D.compSet i k ∩ X.position ⁻¹' Metric.ball x (2 * r) ∩
            {z | τ ≤ X.gaussTilt e (1 / 256) z}) ≤ ENNReal.ofReal η := by
  let x₀ := D.atlas.immersion y₀
  obtain ⟨U, t, p, T, e, P, _, _, _, ρ, W', hU, hyU, ht, hxt, _, hp, hleft, _,
    he, hspan, hproj, _, _, hρ, hW, hyW, _, _, _, _, hderiv, _, _, _, _, _, _, _, _, _, _,
    _, hunif⟩ := exists_limit_plane_and_normalRetraction_patch_of_pos D Λ hΛ y₀ i hy hsmall hτ
  have hs : ContDiffOn ℝ ∞ (D.atlas.immersion ∘ p) t :=
    (D.atlas.contMDiff_immersion.comp_contMDiffOn hp).contDiffOn
  have hd : HasFDerivAt (D.atlas.immersion ∘ p)
      (Submodule.span ℝ (range e)).starProjection x₀ := by
    rw [hspan, hproj, ← hderiv]
    exact ((hs.contDiffAt (ht.mem_nhds hxt)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨σ, hσ, hhigh⟩ := D.exists_highTilt_area_radius_of_pos i hy e he
    (r_ret := p) ((hU.eventually_mem hyU).mono hleft) hd hτ
  have hfix (j) : T.val (e j) = e j := by
    rw [← hproj, ← hspan]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (mem_range_self j))
  refine ⟨e, T, he, hfix, W' ∩ D.atlas.immersion ⁻¹' Metric.ball x₀ (σ / 2),
    hW.inter (Metric.isOpen_ball.preimage D.atlas.contMDiff_immersion.continuous),
    ⟨hyW, Metric.mem_ball_self (half_pos hσ)⟩, min ρ (σ / 8), lt_min hρ (by linarith), ?_⟩
  intro y hy' r hr η hη
  have hsub : Metric.closedBall (D.atlas.immersion y) (2 * r) ⊆ Metric.ball x₀ σ := by
    intro z hz
    have hd' : dist (D.atlas.immersion y) x₀ < σ / 2 := Metric.mem_ball.mp hy'.2
    have hz' := Metric.mem_closedBall.mp hz
    have hr' := hr.2.trans (min_le_right _ _)
    exact Metric.mem_ball.mpr (by linarith [dist_triangle z (D.atlas.immersion y) x₀])
  have hlow := (hunif y hy'.1 r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩).2.2.2.1
  filter_upwards [hlow, hhigh _ _ hsub η hη] with k hk hk'
  refine ⟨hk.trans (measure_mono ?_), hk'⟩
  intro z hz
  exact ⟨hz.1, hz.2, opNorm_sub_lt_of_gaussTiltScore_lt he hfix hz.2⟩

-- Pointwise form at any fixed smoothing parameter.
example {e : Fin 2 → E} (he : Orthonormal ℝ e)
    {T P : SurfacePlane E} (hT : ∀ i, T.val (e i) = e i) {δ τ : ℝ}
    (hscore : gaussTiltScore e δ P.val < τ) (x : E) :
    ‖T.val x‖ ≤ ‖x‖ ∧
      ‖P.val x - T.val x‖ ≤ Real.sqrt (τ ^ 2 + 2 * δ * τ) * ‖x‖ := by
  obtain ⟨A, _, hA⟩ := T.property
  refine ⟨by rw [← hA]; exact A.norm_starProjection_apply_le x, ?_⟩
  exact (P.val - T.val).le_of_opNorm_le (opNorm_sub_lt_of_gaussTiltScore_lt he hT hscore).le x

assert_no_sorry exists_limit_plane_and_normalRetraction_patch_of_pos
assert_no_sorry exists_limit_plane_and_normalRetraction_patch
assert_no_sorry UnconditionalShrinkerAtlasData.exists_highTilt_area_radius_of_pos
assert_no_sorry opNorm_sub_lt_of_gaussTiltScore_lt
assert_no_sorry UnconditionalShrinkerAtlasData.exists_tendsto_highTilt_area
assert_no_sorry UnconditionalShrinkerAtlasData.exists_highTilt_area_radius

end LeanGeometryTests.IlmanenAtlasHighTiltArea
