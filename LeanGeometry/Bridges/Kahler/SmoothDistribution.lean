module

public import TauCeti.Analysis.Distribution.SingularSupport
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Smoothness of a continuous potential from singular support

A complex-valued distribution with empty singular support has a smooth
representative near every point. On each such neighborhood equality on
tests gives almost-everywhere equality, then continuity identifies the
original real potential with the real part of the smooth function.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory TopologicalSpace Distribution Set
open scoped Distributions ContDiff Topology

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)
variable {U : Opens (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℝ}

/-- A continuous function agrees locally with any smooth representative
of its distribution, and so inherits its smoothness. -/
private theorem contDiffAt_of_smooth_representative (hf : ContinuousOn f U) {x : E} (hx : x ∈ U)
    {V : Set E} (hV : IsOpen V) (hxV : x ∈ V) {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g V)
    (he : ∀ φ : 𝓓(U, ℝ), tsupport φ ⊆ V →
      ofFun U (fun y ↦ (f y : ℂ)) volume ⊤ φ = ∫ y, φ y • g y) :
    ContDiffAt ℝ ∞ f x := by
  let W : Opens E := ⟨(U : Set E) ∩ V, U.isOpen.inter hV⟩
  have hw : x ∈ W := ⟨hx, hxV⟩
  have hu : (W : Set E) ⊆ U := inter_subset_left
  have hv : (W : Set E) ⊆ V := inter_subset_right
  have hc : ContinuousOn (fun y ↦ (f y : ℂ)) U := Complex.continuous_ofReal.comp_continuousOn hf
  have hf' := (hc.mono hu).locallyIntegrableOn (μ := volume) W.isOpen.measurableSet
  have hg' := (hg.continuousOn.mono hv).locallyIntegrableOn (μ := volume) W.isOpen.measurableSet
  have hh : ofFun W (fun y ↦ (f y : ℂ)) volume ⊤ = ofFun W g volume ⊤ := by
    ext φ
    let ψ : 𝓓(U, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hu⟩
    have hψ := he ψ (φ.tsupport_subset.trans hv)
    rw [ofFun_apply (hc.locallyIntegrableOn (μ := volume) U.isOpen.measurableSet)] at hψ
    rw [ofFun_apply hf', ofFun_apply hg']
    exact hψ
  have hfg := Measure.eqOn_open_of_ae_eq (ofFun_injective hf' hg' hh)
    W.isOpen (hc.mono hu) (hg.continuousOn.mono hv)
  have hr : ContDiffAt ℝ ∞ (Complex.re ∘ g) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x (hg.contDiffAt (hV.mem_nhds hxV))
  apply hr.congr_of_eventuallyEq
  filter_upwards [W.isOpen.mem_nhds hw] with y hy
  exact congrArg Complex.re (hfg hy)

/-- Off the singular support, a continuous real potential is smooth. -/
theorem contDiffAt_of_notMem_singularSupport (hf : ContinuousOn f U) {x : E} (hx : x ∈ U)
    (h : x ∉ (ofFun U (fun y ↦ (f y : ℂ)) volume ⊤).singularSupport) :
    ContDiffAt ℝ ∞ f x := by
  obtain ⟨V, hV, hxV, g, hg, he⟩ := (notMem_singularSupport_iff hx).mp h
  exact contDiffAt_of_smooth_representative hf hx hV hxV hg he

/-- If the distribution of a continuous real potential has empty
singular support, the original potential is smooth on the whole chart. -/
theorem contDiffOn_of_singularSupport_eq_empty (hf : ContinuousOn f U)
    (h : (ofFun U (fun y ↦ (f y : ℂ)) volume ⊤).singularSupport = ∅) :
    ContDiffOn ℝ ∞ f U := by
  intro x hx
  have hh := contDiffAt_of_notMem_singularSupport hf hx (eq_empty_iff_forall_notMem.mp h x)
  exact hh.contDiffWithinAt

end LeanGeometry.Kahler
