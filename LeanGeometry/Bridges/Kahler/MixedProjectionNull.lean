module

public import LeanGeometry.Bridges.Kahler.ChartNull
public import LeanGeometry.Geometry.Kahler.MixedCutoff
public import LeanGeometry.Geometry.Kahler.ProjectionCutoff
import LeanGeometry.Geometry.Kahler.ProjectionNull
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-! # Polynomial cutoffs on a short projection

The density with one arbitrary slot and the remaining slots supplied
by squared holomorphic coordinates vanishes almost everywhere over
a proper polynomial hypersurface in the target. This includes the
case where the entire image lies in that hypersurface.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter MeasureTheory MvPolynomial
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X]
local notation "V" => (Fin (n + 1) → ℂ)
local notation "W" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel (n + 1)) (M := X) (realMetricOfPositive a h)

/-- Exact removal of all derivatives of a polynomial cutoff from a
rank-one test tuple. -/
theorem mixedDensity_projectionCutoff (w : ↥(closedForms (n + 1) X)) (u : X → W)
    (hu : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (P : MvPolynomial (Fin n) ℂ) (η : FunR) (k : ℕ) (x : X) :
    mixedDensity w (Fin.cons (ddC _ X (projectionCutoff u hu P k * η))
      (fun i ↦ ddC _ X (smoothProjectionSq u hu i))) x =
    projectionCutoff u hu P k x * mixedDensity w
      (Fin.cons (ddC _ X η) (fun i ↦ ddC _ X (smoothProjectionSq u hu i))) x :=
  mixedDensity_cutoff w u (fun e z hz ↦ (hu e z hz).of_le (by simp))
    (smoothProjectionSq u hu) (smoothProjectionSq_apply u hu)
    η (projectionCutoff u hu P k) _ ((polynomial_transition_contDiff P k).of_le (by simp))
    (projectionCutoff_apply u hu P k) x

private theorem volume_polynomial_exceptional (u : V → W)
    (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0) :
    volume {z : V | ContDiffAt ℂ 2 u z ∧ eval (u z) P = 0 ∧
      cofactorVector (LinearMap.toMatrix' (fderiv ℂ u z).toLinearMap) ≠ 0} = 0 := by
  have hn : rename Fin.succ P ≠ 0 :=
    mt (rename_eq_zero_iff_of_injective P (Fin.succ_injective n)).mp hP
  have h := (rename Fin.succ P).volume_setOfPred_eval_eq_zero hn
  simp only [eval_rename] at h
  exact volume_projection_exceptional u {y : W | eval y P = 0} h

namespace IsPositiveForm

variable [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms (n + 1) X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Vanishing on the discarded locus holds for the given metric
volume. No finiteness of the mixed mass is needed here. -/
theorem ae_mixedDensity_zero_of_eval_eq_zero (hw : IsPositiveForm w)
    (A : ↥(closedForms (n + 1) X)) (u : X → W)
    (hu : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0) :
    ∀ᵐ x ∂μ(w,hw), eval (u x) P = 0 →
      mixedDensity w (Fin.cons A (fun i ↦ ddC _ X (smoothProjectionSq u hu i))) x = 0 := by
  let B : Fin (n + 1) → ↥(closedForms (n + 1) X) :=
    Fin.cons A (fun i ↦ ddC _ X (smoothProjectionSq u hu i))
  let S : Set X := {x | eval (u x) P = 0 ∧ mixedDensity w B x ≠ 0}
  have hc : Continuous u := by
    rw [continuous_iff_continuousAt]
    intro x
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    apply ((hu e _ (e.val.map_source hx)).continuousAt.comp (e.val.continuousAt hx)).congr
    filter_upwards [e.val.open_source.eventually_mem hx] with y hy
    simp only [Function.comp_apply, e.val.left_inv hy]
  have hs : MeasurableSet S :=
    (isClosed_eq ((MvPolynomial.continuous_eval P).comp hc) continuous_const).measurableSet.inter
      (isClosed_eq (hw.mixedDensity_continuous B) continuous_const).measurableSet.compl
  have hn : μ(w,hw) S = 0 := by
    apply hw.volume_null_of_chart hs
    intro e
    refine measure_mono_null ?_ (volume_polynomial_exceptional (u ∘ e.val.symm) P hP)
    rintro z ⟨hz, he, hd⟩
    have h₂ : ContDiffAt ℂ 2 (u ∘ e.val.symm) z := (hu e z hz).of_le (by simp)
    refine ⟨h₂, he, fun hv ↦ hd ?_⟩
    rw [hw.mixedDensity_chart B e hz]
    unfold B
    rw [mixedDet_ddC_sq A u (smoothProjectionSq u hu) (smoothProjectionSq_apply u hu) e hz h₂]
    simp [hv]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with x hx
  exact fun he ↦ Classical.byContradiction fun hd ↦ hx ⟨he, hd⟩

/-- Polynomial cutoffs converge to one wherever the tested mixed
density is nonzero, up to a volume-null set. -/
theorem ae_tendsto_projectionCutoff (hw : IsPositiveForm w)
    (A : ↥(closedForms (n + 1) X)) (u : X → W)
    (hu : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0) :
    ∀ᵐ x ∂μ(w,hw), mixedDensity w (Fin.cons A
      (fun i ↦ ddC _ X (smoothProjectionSq u hu i))) x ≠ 0 →
      Tendsto (fun k ↦ projectionCutoff u hu P k x) atTop (𝓝 1) := by
  filter_upwards [hw.ae_mixedDensity_zero_of_eval_eq_zero A u hu P hP] with x hx
  intro hd
  exact (tendsto_congr' (projectionCutoff_eventually_one u hu P (mt hx hd))).mpr tendsto_const_nhds

end IsPositiveForm
end LeanGeometry.Kahler
