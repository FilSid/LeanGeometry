module

public import LeanGeometry.Ilmanen1995.RegularBallSlitEndpoints
public import LeanGeometry.Ilmanen1995.MaterialBankGerms
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Affine inward translations detected by actual oriented scores -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology
open scoped ContDiff

/-- A common positive directional derivative for finitely many genuine
scores gives a uniform affine inward translation. The lower slope for each
score is half its directional derivative at the center. -/
public theorem exists_quantitative_score_translation
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {U : Set E} (hU : IsOpen U) {p v : E} (hp : p ∈ U) (g : ι → E → ℝ)
    (hg : ∀ i, ContDiffOn ℝ 1 (g i) U) (hInner : ∀ i, 0 < fderiv ℝ (g i) p v) :
    ∃ r > 0, ∃ ε > 0, ball p r ⊆ U ∧
      ∀ x ∈ ball p (r/2), ∀ t ∈ Icc (0 : ℝ) ε,
        x + t • v ∈ ball p r ∧
        ∀ i, g i x + (fderiv ℝ (g i) p v / 2) * t ≤ g i (x + t • v) := by
  let a (i : ι) := fderiv ℝ (g i) p v / 2
  have hDer (i : ι) : ∀ᶠ z in 𝓝 p, a i < fderiv ℝ (g i) z v := by
    have hCont := ((hg i).contDiffAt (hU.mem_nhds hp)).continuousAt_fderiv (by decide)
    exact (hCont.clm_apply continuousAt_const).preimage_mem_nhds
      (Ioi_mem_nhds (half_lt_self (hInner i)))
  have hNear : ∀ᶠ z in 𝓝 p, z ∈ U ∧ ∀ i, a i < fderiv ℝ (g i) z v :=
    (show ∀ᶠ z in 𝓝 p, z ∈ U from hU.mem_nhds hp).and (eventually_all.mpr hDer)
  obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.mp hNear
  let ε := r / (2 * (‖v‖+1))
  have hNorm : 0 < ‖v‖ + 1 := by positivity
  have hε : 0 < ε := div_pos hr (mul_pos two_pos hNorm)
  have hStep {x : E} (hx : x ∈ ball p (r/2)) {t : ℝ} (ht : t ∈ Icc 0 ε) :
      x + t • v ∈ ball p r := by
    rw [mem_ball,dist_eq_norm] at hx ⊢
    have hBound : ‖t • v‖ ≤ r/2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      calc
        t * ‖v‖ ≤ t * (‖v‖+1) := mul_le_mul_of_nonneg_left (by linarith) ht.1
        _ ≤ ε * (‖v‖+1) := mul_le_mul_of_nonneg_right ht.2 hNorm.le
        _ = r/2 := by dsimp [ε]; field_simp
    calc
      ‖(x + t • v)-p‖ = ‖(x-p) + t • v‖ := by rw [show (x + t • v)-p = (x-p) + t • v by abel]
      _ ≤ ‖x-p‖ + ‖t • v‖ := norm_add_le _ _
      _ < r := by linarith
  refine ⟨r,hr,ε,hε,fun z hz ↦ (hSub hz).1,fun x hx t ht ↦ ⟨hStep hx ht,?_⟩⟩
  intro i
  let a₀ := a i
  let ξ (s : ℝ) := x + s • v
  let ψ (s : ℝ) := g i (ξ s) - a₀*s
  have hξ (s : ℝ) (hs : s ∈ Icc 0 ε) : HasDerivAt ψ (fderiv ℝ (g i) (ξ s) v - a₀) s := by
    have hDiff := ((hg i).contDiffAt (hU.mem_nhds (hSub (hStep hx hs)).1)).differentiableAt (by decide)
    have hξDiff : HasDerivAt ξ v s := by
      simpa only [id_eq,one_smul,ξ] using ((hasDerivAt_id s).smul_const v).const_add x
    have hψ := hDiff.hasFDerivAt.comp_hasDerivAt s hξDiff
    have hSub := hψ.sub ((hasDerivAt_id s).const_mul a₀)
    convert hSub using 1
    · exact funext (fun _ ↦ rfl)
    · rw [mul_one]
  have hMono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) ε)
    (f := ψ) (f' := fun s ↦ fderiv ℝ (g i) (ξ s) v - a₀)
    (fun s hs ↦ (hξ s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hξ s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ sub_nonneg.mpr ((hSub (hStep hx (interior_subset hs))).2 i).le)
  have h := hMono (left_mem_Icc.mpr hε.le) ht ht.1
  change g i (x + (0 : ℝ) • v) - a₀ * 0 ≤ g i (x + t • v) - a₀ * t at h
  simp only [zero_smul,add_zero,mul_zero,sub_zero] at h
  exact le_sub_iff_add_le.mp h

namespace MaterialBankGerm

/-- A connected material germ that avoids the zero set of a locally
continuous score selects exactly one of its two strict signs. -/
public theorem existsUnique_isOn_scalarSign {M : Type*} [TopologicalSpace M] {A W : Set M}
    {x : M} (g : MaterialBankGerm A x) {f : M → ℝ} (hW : IsOpen W) (hx : x ∈ W)
    (hCont : ContinuousOn f W) (hAvoid : g.IsOn {y | f y ≠ 0}) :
    ∃! s : Bool, g.IsOn {y | if s then 0 < f y else f y < 0} := by
  have hUnique : ∀ s t : Bool, g.IsOn {y | if s then 0 < f y else f y < 0} →
      g.IsOn {y | if t then 0 < f y else f y < 0} → s = t := by
    intro s t hs ht
    cases s <;> cases t
    · rfl
    · exact (g.not_isOn_empty (isOn_mono (isOn_inter_iff.mpr ⟨hs,ht⟩)
        (fun y hy ↦ False.elim (lt_asymm (show f y < 0 from hy.1) (show 0 < f y from hy.2))))).elim
    · exact (g.not_isOn_empty (isOn_mono (isOn_inter_iff.mpr ⟨hs,ht⟩)
        (fun y hy ↦ False.elim (lt_asymm (show 0 < f y from hy.1) (show f y < 0 from hy.2))))).elim
    · rfl
  suffices ∃ s : Bool, g.IsOn {y | if s then 0 < f y else f y < 0} by
    obtain ⟨s,hs⟩ := this
    exact ⟨s,hs,fun t ht ↦ hUnique t s ht hs⟩
  induction g using Quotient.inductionOn with
  | _ rep =>
    rcases rep with ⟨P,⟨J,B,j,rfl⟩⟩
    change (MaterialBankGerm.ofBank B j).IsOn {y | f y ≠ 0} at hAvoid
    obtain ⟨V,hV,hVo,hxV⟩ := eventually_nhds_iff.mp ((isOn_ofBank_iff B j).mp hAvoid)
    obtain ⟨W',hWo',hxW',hW',hConn⟩ := B.shrink (W ∩ V) (hW.inter hVo) ⟨hx,hxV⟩
    have hWsub : W' ∩ B.banks.bank j ⊆ W := fun _ hy ↦ (hW' hy.1).1.1
    have hNo (y : M) (hy : y ∈ W' ∩ B.banks.bank j) : f y ≠ 0 :=
      hV y (hW' hy.1).1.2 hy.2
    rcases (hConn j).isPreconnected.mapsTo_Ioi_or_Iio (hCont.mono hWsub) hNo with h | h
    · refine ⟨true,(isOn_ofBank_iff B j).mpr ?_⟩
      have hN : ∀ᶠ z in 𝓝 x, z ∈ W' := hWo'.mem_nhds hxW'
      exact hN.mono fun y hy hyB ↦ h ⟨hy,hyB⟩
    · refine ⟨false,(isOn_ofBank_iff B j).mpr ?_⟩
      have hN : ∀ᶠ z in 𝓝 x, z ∈ W' := hWo'.mem_nhds hxW'
      exact hN.mono fun y hy hyB ↦ h ⟨hy,hyB⟩

end MaterialBankGerm

end LeanGeometry.Ilmanen1995
