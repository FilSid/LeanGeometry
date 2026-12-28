module

public import LeanGeometry.Geometry.Kahler.DualField
public import LeanGeometry.Geometry.Kahler.ConeGradient
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Scalar multiples of the Kähler gradient on a noncompact manifold

Use the real model and its transition maps as in KAWA's DualField.
The multiplier can localize the field and insert a volume weight.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm
open KAWA Bundle Filter IsManifold
open scoped Manifold ContDiff Topology
noncomputable section
attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private def raw (hw : IsPositiveForm w) (t p : FunR) (x : X) : TangentSpace J x :=
  euclideanModelEquiv n (t x • hw.chartGradient p (achart V x) (chartAt V x x))

private theorem raw_chart (hw : IsPositiveForm w) (t p : FunR)
    (e : Chart n X) {x : X} (hx : x ∈ e.val.source) :
    ((tangentBundleCore J X).localTriv e ⟨x, hw.raw t p x⟩).2 =
      euclideanModelEquiv n (t x • hw.chartGradient p e (e.val x)) := by
  let a := achart V x
  have ha : x ∈ a.val.source := mem_chart_source V x
  change (tangentBundleCore J X).coordChange a e x
    (euclideanModelEquiv n (t x • hw.chartGradient p a (a.val x))) = _
  rw [realEuclideanModel_coordChange a e ha hx, ← Complex.coe_smul, map_smul, Complex.coe_smul,
    hw.chartGradient_change p a e (a.val.map_source ha) (by rwa [a.val.left_inv ha]),
    a.val.left_inv ha]

/-- The smooth tangent section t∇p in the real Euclidean model. -/
def scaledGradientField (hw : IsPositiveForm w) (t p : FunR) :
    Cₛ^∞⟮J; E, (TangentSpace J : X → Type _)⟯ where
  toFun := hw.raw t p
  contMDiff_toFun := by
    intro x
    rw [contMDiffAt_section_iff]
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source V x
    have hc : ContMDiffAt J 𝓘(ℝ, V) ∞ e.val x := by
      rw [realEuclideanModel, ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_left]
      let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
      exact contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas e.property) hx
    have hz := e.val.map_source hx
    have hd : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞
        (euclideanModelEquiv n ∘ fun y ↦ t (e.val.symm y) • hw.chartGradient p e y) (e.val x) :=
      contMDiffAt_iff_contDiffAt.mpr ((euclideanModelEquiv n).contDiff.contDiffAt.comp _
        ((smooth_in_chart t e hz).smul (hw.chartGradient_smooth p e hz)))
    apply (hd.comp x hc).congr_of_eventuallyEq
    filter_upwards [e.val.open_source.mem_nhds hx] with y hy
    simp only [Function.comp_apply, e.val.left_inv hy]
    exact hw.raw_chart t p e hy

/-- Value of the global section in the model tangent space at x. -/
theorem scaledGradientField_apply (hw : IsPositiveForm w) (t p : FunR) (x : X) :
    hw.scaledGradientField t p x =
      (euclideanModelEquiv n (t x • hw.chartGradient p (achart V x) (chartAt V x x)) :
        TangentSpace J x) := by
  rfl

theorem scaledGradientField_hasCompactSupport [T2Space X] (hw : IsPositiveForm w) (t p : FunR)
    (ht : HasCompactSupport (t : X → ℝ)) : HasCompactSupport (hw.scaledGradientField t p) := by
  refine HasCompactSupport.of_support_subset_isCompact ht ?_
  intro x hx
  apply subset_tsupport
  intro hz
  apply hx
  change euclideanModelEquiv n (t x • hw.chartGradient p (achart V x) (chartAt V x x)) = 0
  rw [show t x = 0 from hz, zero_smul, map_zero]

/-- Local expression in the preferred tangent trivialization. -/
theorem scaledGradientField_model_germ (hw : IsPositiveForm w) (t p : FunR)
    (a : X) {z : V} (hz : z ∈ (chartAt V a).target) :
    (fun y : E ↦ (trivializationAt E (TangentSpace J) a
      ⟨(extChartAt J a).symm y, hw.scaledGradientField t p ((extChartAt J a).symm y)⟩).2)
    =ᶠ[𝓝 (euclideanModelEquiv n z)]
      euclideanModelEquiv n ∘ (fun y ↦ t ((chartAt V a).symm y) •
        hw.chartGradient p (achart V a) y) ∘ (euclideanModelEquiv n).symm := by
  let q := euclideanModelEquiv n
  have ht : ∀ᶠ y in 𝓝 (q z), q.symm y ∈ (chartAt V a).target :=
    q.symm.continuous.continuousAt.eventually
      ((chartAt V a).open_target.eventually_mem (by rwa [q.symm_apply_apply]))
  filter_upwards [ht] with y hy
  have h := hw.raw_chart t p (achart V a) ((chartAt V a).map_target hy)
  change _ = euclideanModelEquiv n (t ((chartAt V a).symm (q.symm y)) •
    hw.chartGradient p (achart V a) (chartAt V a ((chartAt V a).symm (q.symm y)))) at h
  rw [(chartAt V a).right_inv hy] at h
  exact h

end
end LeanGeometry.Kahler.IsPositiveForm
