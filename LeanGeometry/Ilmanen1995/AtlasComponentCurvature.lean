module

public import LeanGeometry.Ilmanen1995.NormalCurvatureComparison
public import LeanGeometry.Ilmanen1995.SupportNormalCurvature
public import LeanGeometry.Ilmanen1995.BlowupAtlasMacroComponents
import Mathlib.Tactic.Linarith

/-! # Curvature of the chosen atlas chart at sheet crossings

A finite cover of the chart by closed supports yields a single sheet whose
preimage has interior accumulating at the given point. This suffices to
compare curvatures even when several supports pass through the same point.
-/

namespace LeanGeometry.Ilmanen1995
open Function Filter MeasureTheory Metric Set Topology
open scoped ContDiff Matrix
local notation "P" => ℝ × ℝ
local notation "D₁" => fderiv ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → P)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {m : ℕ} {V : Fin m → Measure (SurfaceVarifoldPoint E)}

/-- At a crossing, agreement with one regular sheet on a set of interior
points accumulating at the center realizes the exact maximum curvature.
Only those supports through the center need to be regular there. -/
public theorem exists_chartMaxNormalCurvature_eq_of_finite_cover
    {G : P → E} {x : P} {U : Set E}
    (hG : ContDiffAt ℝ 2 G x)
    (hi : LinearIndependent ℝ (fun i ↦ D₁ G x (frame i)))
    (hinj : ∀ᶠ y in 𝓝 x, Injective (D₁ G y))
    (hcov : ∀ᶠ y in 𝓝 x, ∃ j, G y ∈ (surfaceVarifoldMass (V j)).support)
    (hpatch : ∀ j, G x ∈ (surfaceVarifoldMass (V j)).support →
      HasUnitSmoothShrinkerGraphAt (V j) U (G x)) :
    ∃ j, G x ∈ (surfaceVarifoldMass (V j)).support ∧
      chartMaxNormalCurvature G x = supportMaxNormalCurvature
        (surfaceVarifoldMass (V j)).support (G x) := by
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hG.eventually (by simp)).and hcov)
  let C (j : Fin m) := closedBall x r ∩ G ⁻¹' (surfaceVarifoldMass (V j)).support
  have hg : ContinuousOn G (closedBall x r) :=
    fun _ hy ↦ (hsub hy).1.continuousAt.continuousWithinAt
  have hC (j : Fin m) : IsClosed (C j) :=
    hg.preimage_isClosed_of_isClosed isClosed_closedBall Measure.isClosed_support
  have hcover : ball x r ⊆ ⋃ j, C j := by
    intro y hy
    have hy' := ball_subset_closedBall hy
    obtain ⟨j, hj⟩ := (hsub hy').2
    exact mem_iUnion.mpr ⟨j, hy', hj⟩
  obtain ⟨j, hj⟩ := mem_closure_interior_of_finite_closed_cover isOpen_ball hC hcover x
    (mem_ball_self hr)
  have hx := ((closure_minimal interior_subset (hC j)) hj).2
  refine ⟨j, hx, ?_⟩
  obtain ⟨_, p, T, F, _, h, hxU, _, _, _, _, hF, _⟩ := hpatch j hx
  have hF2 : ContDiffOn ℝ 2 F T := hF.of_le (by simp)
  rw [h.supportMaxNormalCurvature_eq hF2 hxU]
  have hp := (h.regular.1 _ hxU).1
  have hcF := continuousAt_chartMaxNormalCurvature
    (hF2.contDiffAt (h.2.1.mem_nhds hp)) (h.regular.2.2 _ hp).2.2.2 (by
      filter_upwards [h.2.1.mem_nhds hp] with a ha
      exact (h.regular.2.2 a ha).2.2.1)
  have hcG := continuousAt_chartMaxNormalCurvature hG hi hinj
  have hc := (hcF.comp p.continuous.continuousAt).comp hG.continuousAt
  have : NeBot (𝓝[interior (C j)] x) := mem_closure_iff_nhdsWithin_neBot.mp hj
  refine tendsto_nhds_unique_of_eventuallyEq
    (hcG.tendsto.mono_left (nhdsWithin_le_nhds (s := interior (C j))))
    (hc.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hinj,
    mem_nhdsWithin_of_mem_nhds (hG.continuousAt.eventually (h.1.mem_nhds hxU.2))]
    with y hy hyi hyU
  refine h.chartMaxNormalCurvature_eq hF2 hyU (hsub (interior_subset hy).1).1 hyi ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp hy] with w hw
  exact hw.2

namespace UnconditionalShrinkerAtlasData
variable {M : Type*} [TopologicalSpace M] [ChartedSpace P M] [MeasurableSpace M]
    [BorelSpace M] [BorelSpace E] {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

/-- Pass a bound on maximum normal curvature for each regular sheet through
the center to the chosen chart in the glued atlas, with a factor two. -/
public theorem chosen_curvature_le_of_cover (y : D.atlas.manifold)
    {s K : ℝ} {U : Set E} (hs : 0 < s) (hW : surfaceVarifoldMass W = ν (-1))
    (hcov : ∀ q ∈ (surfaceVarifoldMass W).support ∩ ball (D.atlas.immersion y) s,
      ∃ j, q ∈ (surfaceVarifoldMass (V j)).support)
    (hpatch : ∀ j, D.atlas.immersion y ∈ (surfaceVarifoldMass (V j)).support →
      HasUnitSmoothShrinkerGraphAt (V j) U (D.atlas.immersion y))
    (hcurv : ∀ j, D.atlas.immersion y ∈ (surfaceVarifoldMass (V j)).support →
      s * supportMaxNormalCurvature (surfaceVarifoldMass (V j)).support (D.atlas.immersion y) ≤ K) :
    let i := D.atlas.chosenIdx y
    Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i y)) * s ≤
      2 * K := by
  let i := D.atlas.chosenIdx y
  let x := D.atlas.sheetChart i y
  let G := D.atlas.G i
  have hy : y ∈ (D.atlas.sheetChart i).source := mem_chart_source P y
  have hx : x ∈ D.atlas.V i := by
    have hh := (D.atlas.sheetChart i).map_source hy
    rwa [D.atlas.sheetChart_target] at hh
  have he : G x = D.atlas.immersion y := by
    have hh : (D.atlas.sheetChart i).symm x = y := (D.atlas.sheetChart i).left_inv hy
    rw [D.atlas.sheetChart_symm_apply i x hx] at hh
    exact congrArg D.atlas.immersion hh
  have hn := (D.atlas.isOpen_V i).mem_nhds hx
  have hG : ContDiffAt ℝ 2 G x := ((D.atlas.smooth i).contDiffAt hn).of_le (by simp)
  have hi := (D.atlas.chart i).regular.2.2 x hx
  have hinj : ∀ᶠ z in 𝓝 x, Injective (D₁ G z) := by
    filter_upwards [hn] with z hz
    exact ((D.atlas.chart i).regular.2.2 z hz).2.2.1
  have hball : G x ∈ ball (D.atlas.immersion y) s := he.symm ▸ mem_ball_self hs
  have hcover : ∀ᶠ z in 𝓝 x, ∃ j, G z ∈ (surfaceVarifoldMass (V j)).support := by
    filter_upwards [hn, hG.continuousAt.eventually (isOpen_ball.mem_nhds hball)] with z hz hb
    have hmem : G z ∈ range D.atlas.immersion := ⟨D.atlas.ιMap i ⟨z, hz⟩, rfl⟩
    rw [D.range_eq, ← hW] at hmem
    exact hcov _ ⟨hmem.1, hb⟩
  obtain ⟨j, hj, heq⟩ := exists_chartMaxNormalCurvature_eq_of_finite_cover
    (U := U) hG hi.2.2.2 hinj hcover (by rw [he]; exact hpatch)
  have h := sqrt_chartSecondFundamentalSq_le_two_mul_chartMaxNormalCurvature hG hi.2.2.1 basis
  rw [heq, he] at h
  rw [he] at hj
  change Real.sqrt (chartSecondFundamentalSq G basis x) * s ≤ 2 * K
  linarith only [mul_le_mul_of_nonneg_right h hs.le, hcurv j hj]

end UnconditionalShrinkerAtlasData
end LeanGeometry.Ilmanen1995
