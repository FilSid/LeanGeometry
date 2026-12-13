module

public import LeanGeometry.Ilmanen1995.PartitionFlux
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Topology
open Huisken1990 (chartGradient dualTangent surfaceDensity contDiffAt_dualTangent)

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smooth supported material weights give measurable and integrable chart
partition fluxes from the compact support of the weight alone. -/
public theorem continuous_and_integrable_materialPartitionFlux_of_compact_support [TopologicalSpace M]
    (a : OpenPartialHomeomorph M Plane) (p : Plane → M) (hp : EqOn p a.symm a.target)
    (F Y : M → E) (χ : M → ℝ) (hY : Continuous Y)
    (hF : ContDiffOn ℝ 2 (F ∘ p) a.target)
    (hImm : ∀ z ∈ a.target, LinearIndependent ℝ (fun i ↦ fderiv ℝ (F ∘ p) z (frame i)))
    (hχ : ContDiffOn ℝ 1 (χ ∘ p) a.target)
    (hSupp : tsupport χ ⊆ a.source) (hComp : HasCompactSupport χ) :
    Continuous (materialPartitionFlux a p F Y χ) ∧
    Integrable (a.target.indicator (fun z ↦
      ⟪chartGradient (F ∘ p) frame (χ ∘ p) z, Y (p z)⟫_ℝ *
        surfaceDensity (F ∘ p) frame z)) volume := by
  let G := chartGradient (F ∘ p) frame (χ ∘ p)
  let K := a '' tsupport χ
  have hK : IsCompact K := hComp.image_of_continuousOn (a.continuousOn.mono hSupp)
  have hKTarget : K ⊆ a.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact a.map_source (hSupp hx)
  have hpC (z : Plane) (hz : z ∈ a.target) : ContinuousAt p z :=
    ((a.symm.continuousOn z hz).continuousAt (a.open_target.mem_nhds hz)).congr
      ((a.open_target.eventually_mem hz).mono fun y hy ↦ (hp hy).symm)
  have hG (z : Plane) (hz : z ∈ a.target) : ContinuousAt G z := by
    have hFz := (hF z hz).contDiffAt (a.open_target.mem_nhds hz)
    have hχz := (hχ z hz).contDiffAt (a.open_target.mem_nhds hz)
    have hV (i : Fin 2) : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ (F ∘ p) w (frame i)) z :=
      (hFz.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hTerm (i : Fin 2) : ContinuousAt (fun w ↦
      fderiv ℝ (χ ∘ p) w (frame i) • dualTangent (fun j ↦ fderiv ℝ (F ∘ p) w (frame j)) i) z :=
      ((hχz.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).smul
        (contDiffAt_dualTangent hV (hImm z hz) i).continuousAt
    change ContinuousAt (fun w ↦ chartGradient (F ∘ p) frame (χ ∘ p) w) z
    simp only [chartGradient, Fin.sum_univ_two]
    exact (hTerm 0).add (hTerm 1)
  have hG0 (z : Plane) (hz : z ∈ a.target) (hzK : z ∉ K) : G z = 0 := by
    have hpz : p z ∉ tsupport χ := by
      intro h
      apply hzK
      refine ⟨p z, h, ?_⟩
      rw [hp hz, a.right_inv hz]
    have hNear : χ ∘ p =ᶠ[𝓝 z] fun _ ↦ 0 :=
      (hpC z hz).tendsto (((isClosed_tsupport χ).isOpen_compl.eventually_mem hpz).mono
        fun y hy ↦ notMem_support.mp (fun h ↦ hy (subset_tsupport χ h)))
    have hD := (hNear.fderiv_eq (𝕜 := ℝ)).trans (fderiv_const_apply (x := z) (0 : ℝ))
    simp only [G, chartGradient, hD, zero_apply, zero_smul, Finset.sum_const_zero]
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ a.source
    · have hAX := (a.continuousOn x hx).continuousAt (a.open_source.mem_nhds hx)
      exact (((hG (a x) (a.map_source hx)).comp hAX).inner hY.continuousAt).congr
        ((a.open_source.eventually_mem hx).mono fun y hy ↦ by
          simp only [materialPartitionFlux, G, Function.comp_apply, indicator_of_mem hy])
    · have hxχ : x ∉ tsupport χ := fun h ↦ hx (hSupp h)
      apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.eventually_mem hxχ] with y hy
      by_cases hyS : y ∈ a.source
      · have hyK : a y ∉ K := by
          intro hyK
          obtain ⟨w, hw, hwy⟩ := hyK
          exact hy ((a.injOn (hSupp hw) hyS hwy) ▸ hw)
        rw [materialPartitionFlux, indicator_of_mem hyS]
        change 0 = ⟪G (a y), Y y⟫_ℝ
        rw [hG0 _ (a.map_source hyS) hyK, inner_zero_left]
      · rw [materialPartitionFlux, indicator_of_notMem hyS]
  · let Q := a.target.indicator (fun z ↦ ⟪G z, Y (p z)⟫_ℝ *
        surfaceDensity (F ∘ p) frame z)
    have hQ0 (z : Plane) (hz : z ∉ K) : Q z = 0 := by
      by_cases hzT : z ∈ a.target
      · simp only [Q, indicator_of_mem hzT, hG0 z hzT hz, inner_zero_left, zero_mul]
      · exact indicator_of_notMem hzT _
    have hQ : Continuous Q := by
      apply continuous_iff_continuousAt.mpr
      intro z
      by_cases hz : z ∈ a.target
      · have hFz := (hF z hz).contDiffAt (a.open_target.mem_nhds hz)
        have hV (i : Fin 2) : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ (F ∘ p) w (frame i)) z :=
          (hFz.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
        have hJ : ContinuousAt (surfaceDensity (F ∘ p) frame) z := by
          change ContinuousAt (fun w ↦ Real.sqrt
            (Matrix.gram ℝ (fun i ↦ fderiv ℝ (F ∘ p) w (frame i))).det) z
          apply Real.continuous_sqrt.continuousAt.comp
          exact continuous_id.matrix_det.continuousAt.comp (continuousAt_pi.mpr
            (fun i ↦ continuousAt_pi.mpr (fun j ↦ ((hV i).inner ℝ (hV j)).continuousAt)))
        exact (((hG z hz).inner (hY.continuousAt.comp (hpC z hz))).mul hJ).congr
          ((a.open_target.eventually_mem hz).mono fun _ hy ↦ (indicator_of_mem hy _).symm)
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        exact (hK.isClosed.isOpen_compl.eventually_mem (fun h ↦ hz (hKTarget h))).mono
          (fun y hy ↦ (hQ0 y hy).symm)
    have hQcomp : HasCompactSupport Q := hK.of_isClosed_subset (isClosed_tsupport Q)
      (closure_minimal (fun z hz ↦ by by_contra h; exact hz (hQ0 z h)) hK.isClosed)
    exact hQ.integrable_of_hasCompactSupport hQcomp

end LeanGeometry.Ilmanen1995
