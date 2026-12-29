module

public import LeanGeometry.Geometry.Kahler.FiberVarianceEnergy
public import LeanGeometry.Geometry.Kahler.DualField
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Complex coordinate fields as smooth real tangent sections

The underlying real tangent vector of a complex field is represented
in the Euclidean model of the real divergence theorem. Both complex
test multipliers and positive changes of volume are allowed.
-/

public section
namespace LeanGeometry.Kahler
open KAWA Bundle Filter IsManifold
open scoped Manifold ContDiff Topology
noncomputable section
attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

/-- Smoothness and the vector transformation law in the holomorphic atlas. -/
structure IsSmoothChartField (Z : Chart n X → V → V) : Prop where
  smooth : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℝ ∞ (Z e) z
  change : ∀ (e q : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ q.val.source →
    fderiv ℂ (q.val ∘ e.val.symm) z (Z e z) = Z q (q.val (e.val.symm z))

/-- The field used to test against a second complex function. -/
theorem IsPositiveForm.isSmoothChartField_conj_barGradient (hw : IsPositiveForm w) (t u : FunC) :
    IsSmoothChartField (fun e z ↦ star (t (e.val.symm z)) • hw.chartBarGradient u e z) where
  smooth e z hz := (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp z
    (smooth_complex_in_chart t e hz)).smul (hw.chartBarGradient_smooth u e hz)
  change e q z hz hx := by
    rw [map_smul, hw.chartBarGradient_change u e q hz hx, q.val.left_inv hx]

namespace IsSmoothChartField

variable {Z : Chart n X → (Fin n → ℂ) → Fin n → ℂ}

/-- Multiplication by a smooth real weight preserves the transformation law. -/
theorem reweight (hZ : IsSmoothChartField Z) (s : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) :
    IsSmoothChartField (fun e z ↦ Real.exp (s (e.val.symm z)) • Z e z) where
  smooth e z hz := (smooth_in_chart s e hz).exp.smul (hZ.smooth e z hz)
  change e q z hz hx := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul, hZ.change e q z hz hx, q.val.left_inv hx]

private def raw (Z : Chart n X → V → V) (x : X) : TangentSpace J x :=
  euclideanModelEquiv n (Z (achart V x) (chartAt V x x))

private theorem raw_chart (hZ : IsSmoothChartField Z)
    (e : Chart n X) {x : X} (hx : x ∈ e.val.source) :
    ((tangentBundleCore J X).localTriv e ⟨x, raw Z x⟩).2 =
      euclideanModelEquiv n (Z e (e.val x)) := by
  let a := achart V x
  have ha : x ∈ a.val.source := mem_chart_source V x
  change (tangentBundleCore J X).coordChange a e x (euclideanModelEquiv n (Z a (a.val x))) = _
  rw [realEuclideanModel_coordChange a e ha hx,
    hZ.change a e _ (a.val.map_source ha) (by rwa [a.val.left_inv ha]), a.val.left_inv ha]

/-- The corresponding smooth section in the real Euclidean model. -/
def sectionOfField (hZ : IsSmoothChartField Z) :
    Cₛ^∞⟮J; E, (TangentSpace J : X → Type _)⟯ where
  toFun := raw Z
  contMDiff_toFun := by
    intro x
    rw [contMDiffAt_section_iff]
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source V x
    have hc : ContMDiffAt J 𝓘(ℝ, V) ∞ e.val x := by
      rw [realEuclideanModel, ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_left]
      let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
      exact contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas e.property) hx
    have hd : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (euclideanModelEquiv n ∘ Z e) (e.val x) :=
      contMDiffAt_iff_contDiffAt.mpr ((euclideanModelEquiv n).contDiff.contDiffAt.comp _
        (hZ.smooth e _ (e.val.map_source hx)))
    apply (hd.comp x hc).congr_of_eventuallyEq
    filter_upwards [e.val.open_source.mem_nhds hx] with y hy
    exact hZ.raw_chart e hy

/-- Evaluate a smooth field in the preferred tangent trivialization at its center. -/
theorem sectionOfField_apply (hZ : IsSmoothChartField Z) (x : X) :
    hZ.sectionOfField x =
      (euclideanModelEquiv n (Z (achart V x) (chartAt V x x)) : TangentSpace J x) := by
  rfl

/-- Local expression in the preferred tangent trivialization. -/
theorem sectionOfField_model_germ (hZ : IsSmoothChartField Z)
    (a : X) {z : V} (hz : z ∈ (chartAt V a).target) :
    (fun y : E ↦ (trivializationAt E (TangentSpace J) a
      ⟨(extChartAt J a).symm y, hZ.sectionOfField ((extChartAt J a).symm y)⟩).2)
    =ᶠ[𝓝 (euclideanModelEquiv n z)]
      euclideanModelEquiv n ∘ Z (achart V a) ∘ (euclideanModelEquiv n).symm := by
  let q := euclideanModelEquiv n
  have ht : ∀ᶠ y in 𝓝 (q z), q.symm y ∈ (chartAt V a).target :=
    q.symm.continuous.continuousAt.eventually
      ((chartAt V a).open_target.eventually_mem (by rwa [q.symm_apply_apply]))
  filter_upwards [ht] with y hy
  have h := hZ.raw_chart (achart V a) ((chartAt V a).map_target hy)
  change _ = euclideanModelEquiv n (Z (achart V a) (chartAt V a ((chartAt V a).symm (q.symm y)))) at h
  rw [(chartAt V a).right_inv hy] at h
  exact h

end IsSmoothChartField
end
end LeanGeometry.Kahler
