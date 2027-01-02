module

public import LeanGeometry.Ilmanen1995.WindowCone
public import LeanGeometry.Ilmanen1995.WindowScaling
import all LeanGeometry.Ilmanen1995.ScaledRegularCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Embedded material cuts in a prescribed physical annulus -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set MeasureTheory Topology Metric
open scoped ContDiff Manifold ENNReal

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [BorelSpace E] [Nonempty M] {S : ProperImmersedSurfaceSlice M E}
    {p : E} {D ε a : ℝ}

/-- The nominal inner scale is a quarter of the outer radius in (22).
Only the half-sized closed ball is needed for curvature semicontinuity. -/
public theorem exists_window_cut_at_scale {F : Set ℝ}
    (hF : IsCompact F) (hsub : F ⊆ Ioo (1:ℝ) 2) (hvF : 1/2 < volume.real F)
    (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position)
    (ha : 0 < a) (hε : ε ∈ Ioc 0 (windowTolerance D))
    (hm : (surfaceVarifoldMass S.varifold) (closedBall p (2*a)) <
      ENNReal.ofReal (Real.pi*(windowCountBound D:ℝ)/4 * a^2))
    (he : S.curvatureEnergyMeasure (closedBall p (2*a)) < ENNReal.ofReal (ε^2)) :
    ∃ u ∈ F, ∃ n ≤ windowCountBound D, S.IsWindowCut p a (a*u) (windowExcess D ε) n := by
  let Z := S.parabolicZoom p ha
  have hZ : ContMDiff IP 𝓘(ℝ, E) ∞ Z.position := by
    have hg : ContDiff ℝ ∞ (fun z : E ↦ a⁻¹ • (z-p)) :=
      (contDiff_id.sub contDiff_const).const_smul _
    exact hg.contMDiff.comp hS
  have h3 (j) : ContDiffOn ℝ 3 (Z.position ∘ Z.inverse j) (Z.charts j).target := by
    have hc := (hZ.comp_contMDiffOn (Z.chartSmooth j)).contDiffOn
    exact (hc.of_le (by simp : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).congr
      (fun _ hu ↦ congrArg Z.position (Z.inverse_eq _ hu))
  have hE : (∫ x in Z.position ⁻¹' closedBall 0 2, Z.secondFundamentalSq x ∂Z.area) < ε^2 := by
    rw [S.zoom_energy p ha,mul_comm a]
    exact ENNReal.toReal_lt_of_lt_ofReal he
  have hmass : Z.area.real (Z.position ⁻¹' ball 0 2) < Real.pi*(windowCountBound D:ℝ)/4 := by
    rw [S.zoom_area p ha,inv_pow,inv_mul_eq_div,div_lt_iff₀ (by positivity),mul_comm a 2]
    exact ENNReal.toReal_lt_of_lt_ofReal ((measure_mono ball_subset_closedBall).trans_lt hm)
  have hm' : Z.area.real ((fun x ↦ ‖Z.position x-0‖) ⁻¹' Ioo (1:ℝ) 2) <
      Real.pi*(windowCountBound D:ℝ)/4 := by
    let := Z.area_compact_finite
    have hf : Z.area (Z.position ⁻¹' ball 0 2) ≠ ⊤ := ne_top_of_le_ne_top (Z.proper.isCompact_preimage (isCompact_closedBall 0 2)).measure_lt_top.ne
      (measure_mono (preimage_mono (f := Z.position) ball_subset_closedBall))
    refine (measureReal_mono ?_ hf).trans_lt hmass
    intro x hx
    exact mem_ball.mpr ((dist_eq_norm (Z.position x) 0).trans_lt hx.2)
  obtain ⟨u,n,hn,hu,hcut⟩ := exists_unit_window_cut hF hsub hvF hZ h3 hε hm' hE
  exact ⟨u,hu,n,hn,hcut.unzoom⟩

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
