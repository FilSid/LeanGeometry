module

public import LeanGeometry.Ilmanen1995.PeriodicChordBandBranches
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Linarith

/-! # Recovering the original phase in a regular positive-depth band -/

namespace LeanGeometry.Ilmanen1995

open Set Filter Function Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "Phase" => AddCircle (1 : ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_global_contDiff_one_of_contDiffAt
    {γ : ℝ → E} {x : ℝ} (hγ : ContDiffAt ℝ 1 γ x) :
    ∃ γ₀ : ℝ → E, ContDiff ℝ 1 γ₀ ∧ γ₀ =ᶠ[𝓝 x] γ := by
  obtain ⟨A,hA,hDiff⟩ := hγ.contDiffOn (le_refl 1) (by decide)
  obtain ⟨U,hUA,hU,hxU⟩ := mem_nhds_iff.mp hA
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  let c : ContDiffBump x :=
    { rIn := r/4
      rOut := r/2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let γ₀ (t : ℝ) := c t • γ t
  have hSupp : tsupport c ⊆ U := by
    rw [c.tsupport_eq]
    exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hB
  refine ⟨γ₀,contDiff_iff_contDiffAt.mpr (fun t ↦ ?_),?_⟩
  · by_cases ht : t ∈ U
    · exact c.contDiff.contDiffAt.smul (hDiff.contDiffAt
        (Filter.mem_of_superset (hU.mem_nhds ht) hUA))
    · have hzero := notMem_tsupport_iff_eventuallyEq.mp
        (show t ∉ tsupport c from fun h ↦ ht (hSupp h))
      apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [hzero] with s hs
      simp [γ₀,show c s = 0 from hs]
  · filter_upwards [c.eventuallyEq_one] with t ht
    simp [γ₀,show c t = 1 from ht]

/-- At a regular point of the actual unwrapped forward band, the inverse
phase is C¹ on an open neighborhood and is the original circle coordinate.
The trace has a globally C¹ representative of its local germ. These are
the smooth alternative of the inscribed polygon's longitudinal input. -/
public theorem exists_smooth_longitudinal_readout_of_regular_periodicBand
    (e : OpenPartialHomeomorph E (Phase × ℝ)) {x h R : ℝ}
    (hx : ((x : Phase),h) ∈ e.target) (hh : h ∈ Ioo (-R) 0)
    {g : Plane → E} (hg : ContDiffAt ℝ 1 g (x,h))
    (hRead : g =ᶠ[𝓝 ((x,h) : Plane)] (fun z ↦ e.symm ((z.1 : Phase),z.2)))
    (D : Plane ≃L[ℝ] E) (hD : HasFDerivAt g (D : Plane →L[ℝ] E) (x,h)) :
    let γ (t : ℝ) := e.symm ((t : Phase),h)
    let W₀ := {y ∈ e.source | (e y).2 ∈ Ioo (-R) 0}
    ∃ (W : Set E) (q : E → ℝ), IsOpen W ∧ γ x ∈ W ∧ W ⊆ W₀ ∧
      EqOn (fun y ↦ (q y : Phase)) (fun y ↦ (e y).1) W ∧
      q ∘ γ =ᶠ[𝓝 x] id ∧ ContDiffOn ℝ 1 q W ∧
      ∃ γ₀ : ℝ → E, ContDiff ℝ 1 γ₀ ∧ γ₀ =ᶠ[𝓝 x] γ := by
  intro γ W₀
  let a := x - 1/2
  let b := realPeriodicCollar e a
  let q : E → ℝ := Prod.fst ∘ b
  have hTarget : (x,h) ∈ b.target := by
    apply (realPeriodicCollar_mem_target_iff e a _).mpr
    exact ⟨⟨by dsimp [a]; linarith,by dsimp [a]; linarith⟩,hx⟩
  have hForward : g =ᶠ[𝓝 ((x,h) : Plane)] b.symm := by
    exact hRead.trans (Eventually.of_forall fun z ↦ (realPeriodicCollar_symm_apply e a z).symm)
  have hBg : ContDiffAt ℝ 1 (b.symm : Plane → E) (x,h) :=
    hg.congr_of_eventuallyEq hForward.symm
  have hBD : HasFDerivAt (b.symm : Plane → E) (D : Plane →L[ℝ] E) (x,h) :=
    hD.congr_of_eventuallyEq hForward.symm
  have hγb : γ x = b.symm (x,h) := (realPeriodicCollar_symm_apply e a (x,h)).symm
  have hxB : γ x ∈ b.source := hγb.symm ▸ b.map_target hTarget
  have hComp : b (γ x) = (x,h) := hγb.symm ▸ b.right_inv hTarget
  have hInv : ContDiffAt ℝ 1 (b : E → Plane) (γ x) := by
    apply b.symm.contDiffAt_symm hxB
    · change HasFDerivAt (b.symm : Plane → E) (D : Plane →L[ℝ] E) (b (γ x))
      rwa [hComp]
    · change ContDiffAt ℝ 1 (b.symm : Plane → E) (b (γ x))
      rwa [hComp]
  have hQC : ContDiffAt ℝ 1 q (γ x) := hInv.fst
  obtain ⟨A,hA,hqA⟩ := hQC.contDiffOn (le_refl 1) (by decide)
  obtain ⟨O,hOA,hO,hγO⟩ := mem_nhds_iff.mp hA
  let W := (O ∩ b.source) ∩ W₀
  have hW₀ : IsOpen W₀ := e.isOpen_inter_preimage (isOpen_Ioo.preimage continuous_snd)
  have hW : IsOpen W := (hO.inter b.open_source).inter hW₀
  have hγW₀ : γ x ∈ W₀ := by
    change e.symm ((x : Phase),h) ∈ e.source ∧ (e (e.symm ((x : Phase),h))).2 ∈ Ioo (-R) 0
    exact ⟨e.map_target hx,by rw [e.right_inv hx]; exact hh⟩
  have hqγ : q ∘ γ =ᶠ[𝓝 x] id := by
    have hCont : Continuous (fun t : ℝ ↦ (t,h)) := continuous_id.prodMk continuous_const
    have hNear : ∀ᶠ t in 𝓝 x, ((t,h) : Plane) ∈ b.target :=
      hCont.continuousAt.preimage_mem_nhds (b.open_target.mem_nhds hTarget)
    filter_upwards [hNear] with t ht
    change (b (e.symm ((t : Phase),h))).1 = t
    rw [← realPeriodicCollar_symm_apply e a (t,h),b.right_inv ht]
  have hCγ : ContDiffAt ℝ 1 γ x := by
    have ha : ContDiffAt ℝ 1 (fun t : ℝ ↦ (t,h)) x := contDiffAt_id.prodMk contDiffAt_const
    exact (hBg.comp x ha).congr_of_eventuallyEq
      (Eventually.of_forall (fun t ↦ (realPeriodicCollar_symm_apply e a (t,h)).symm))
  exact ⟨W,q,hW,⟨⟨hγO,hxB⟩,hγW₀⟩,inter_subset_right,
    fun _ hy ↦ congrArg Prod.fst (realPeriodicCollar_read e a hy.1.2),
    hqγ,hqA.mono (inter_subset_left.trans (inter_subset_left.trans hOA)),
    exists_global_contDiff_one_of_contDiffAt hCγ⟩

end LeanGeometry.Ilmanen1995
