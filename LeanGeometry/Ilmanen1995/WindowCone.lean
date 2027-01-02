module

public import LeanGeometry.Ilmanen1995.WindowSelection
public import LeanGeometry.Ilmanen1995.WindowBudget
import LeanGeometry.Ilmanen1995.ConeBoundaryMajorant
import LeanGeometry.Ilmanen1995.SimultaneousConeArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The two-cut argument for an arbitrary small-energy surface -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set MeasureTheory Topology Metric
open scoped ContDiff Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "J" => Ioo (1:ℝ) 2

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [BorelSpace E] {S : ProperImmersedSurfaceSlice M E}
    {y : E} {D δ ε : ℝ}

local notation "outer" => S.position ⁻¹' closedBall y 2
local notation "energy" => (∫ x in (outer), S.secondFundamentalSq x ∂S.area)
local notation "shell" => (fun x : M ↦ ‖S.position x-y‖) ⁻¹' J

public theorem RadialCoareaKernel.ae_hasWindowControl (K : S.RadialCoareaKernel y 1)
    (hε : ε ∈ Ioc (0:ℝ) 1) (hδ : δ ≤ 1) (he : energy < ε^2) :
    ∀ᵐ r ∂volume.restrict J, K.HasWindowControl r ε δ := by
  let := S.area_compact_finite
  have hK := S.proper.isCompact_preimage (isCompact_closedBall y 2)
  have hH := (S.continuous_meanCurvature.norm.pow 2).continuousOn.integrableOn_compact
    (μ := S.area) hK
  have hA := S.continuous_secondFundamentalSq.continuousOn.integrableOn_compact
    (μ := S.area) hK
  have hu : (∫ x in (outer), ‖S.meanCurvature x‖^2 ∂S.area) ≤ 2 * ε^2 := by
    have hmono : ∀ x, ‖S.meanCurvature x‖^2 ≤ 2*S.secondFundamentalSq x := by
      intro x
      obtain ⟨i,hix⟩ := S.cover x
      rw [S.secondFundamentalSq_eq_chart hix]
      exact S.norm_meanCurvature_sq_le_two_chartSecondFundamentalSq hix
    have hh := integral_mono hH (hA.const_mul 2) hmono
    rw [integral_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left he.le (by norm_num))
  filter_upwards [K.ae_hasConeAreaBound] with r hcone
  intro n hc hFull hi c hb
  obtain ⟨hC,Z,hZ,hd,hs⟩ := hc.component_split c
  have hsub : materialComponent c ⊆ (outer) := by
    rintro _ ⟨w,_,rfl⟩
    exact closedBall_subset_closedBall (by linarith [hc.1.2] : r ≤ 2) w.property
  refine hcone _ Z hC hZ hd hs hε.1 hε.2 hδ
    ((setIntegral_mono_set hH (.of_forall fun _ ↦ sq_nonneg _) (.of_forall hsub)).trans hu) ?_
  intro z hz
  obtain ⟨hint,hb'⟩ := K.cone_projection_boundary_majorant hc.1.1 hFull hc.2.1 hi c z hz
  exact ⟨hint,hb'.trans hb.le⟩

/-- The threshold and area excess depend only on the area-growth budget.
No component must meet the center, and no lower area ratio is required. -/
public theorem exists_unit_window_cut [Nonempty M] {F : Set ℝ}
    (hF : IsCompact F) (hsub : F ⊆ J) (hvF : 1/2 < volume.real F)
    (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position)
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (hε : ε ∈ Ioc 0 (windowTolerance D))
    (hm : S.area.real (shell) < Real.pi*(windowCountBound D:ℝ)/4)
    (he : energy < ε^2) :
    ∃ r n, n ≤ windowCountBound D ∧ r ∈ F ∧ S.IsWindowCut y 1 r (windowExcess D ε) n := by
  obtain ⟨hL,hb,hδ,hη,hη',_⟩ := window_budget hε
  have hp := hε.1
  exact exists_embedded_window_of_control hF hsub hvF hS hSmooth hL hm
    ((mul_le_mul_of_nonneg_left he.le (by positivity)).trans_lt hb) rfl
    (hη'.trans_lt (by norm_num)) hη
    (fun K ↦ K.ae_hasWindowControl ⟨hp,(hε.2.trans (windowTolerance_le D)).trans
      (by norm_num)⟩ hδ he)

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
