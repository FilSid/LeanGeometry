module

public import LeanGeometry.Geometry.Kahler.RicciDensity
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.FinCases

/-! # From compatible real (1,1)-forms to smooth symplectic forms

Read the given two-form on the underlying real tangent bundle using the distinguished
charts. The original atlas transformation law recovers its values in every chart.
The exterior derivative in the bundle then agrees with the chart exterior derivative.
-/

public section
namespace LeanGeometry.Kahler

open KAWA TauCeti IsManifold Filter Set
open scoped ContDiff Manifold Topology

attribute [local instance] KAWA.real_smooth_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "J" => 𝓘(ℝ, V)

variable (w : ↥(closedForms n X))

private noncomputable def tangentTwoForm : RoughForm J X ℝ 2 :=
  fun x ↦ w.val (achart V x) (chartAt V x x)

private theorem tangentTwoForm_chart (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (u v : V) :
    tangentTwoForm w (e.val.symm z)
      ![mfderiv J J e.val.symm z u, mfderiv J J e.val.symm z v] = w.val e z ![u, v] := by
  let q := achart V (e.val.symm z)
  have hq : e.val.symm z ∈ q.val.source := mem_chart_source _ _
  have hs := contMDiffAt_symm_of_mem_maximalAtlas
    (subset_maximalAtlas (I := J) (n := ∞) e.property) hz
  have hd := (chart_change_contDiffAt e q hz hq).differentiableAt (by simp)
  rw [(hs.mdifferentiableAt (by simp)).mfderiv_abuse,
    ModelWithCorners.range_eq_univ, fderivWithin_univ]
  change w.val q (q.val (e.val.symm z))
    ![fderiv ℝ (q.val ∘ e.val.symm) z u, fderiv ℝ (q.val ∘ e.val.symm) z v] = _
  rw [hd.fderiv_restrictScalars ℝ]
  exact (w.property.2.2 e q z hz hq u v).symm

private theorem tangentTwoForm_inChartAt (x : X) :
    (tangentTwoForm w).inChartAt x =ᶠ[𝓝 (extChartAt J x x)] w.val (achart V x) := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  filter_upwards [e.val.open_target.mem_nhds (e.val.map_source hx)] with z hz
  apply ContinuousAlternatingMap.ext
  intro v
  rw [RoughForm.inChartAt_apply, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  have hd : (fun i ↦ mfderiv J J (extChartAt J x).symm z (v i)) =
      ![mfderiv J J e.val.symm z (v 0), mfderiv J J e.val.symm z (v 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [hd]
  exact (tangentTwoForm_chart w e hz _ _).trans (congrArg (w.val e z) hv.symm)

/-- The real two-form of the given closed (1,1)-form on the underlying smooth manifold. -/
noncomputable def kahlerTwoForm : SmoothTwoForm J X :=
  ⟨tangentTwoForm w, IsSmoothForm.mem_smoothBundleForms <|
    IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun x ↦
      (((w.property.2.1 (achart V x) _
        ((chartAt V x).map_source (mem_chart_source _ _))).1).congr_of_eventuallyEq
        (tangentTwoForm_inChartAt w x)).contDiffWithinAt⟩

/-- Evaluation in the chart used to identify the tangent space with the model. -/
theorem kahlerTwoForm_eval₂ (x : X) (u v : TangentSpace J x) :
    (kahlerTwoForm w).eval₂ x u v = w.val (achart V x) (chartAt V x x) ![u, v] := by
  rw [SmoothBundleForm.eval₂_apply]
  rfl

/-- Pulling back the form to any holomorphic chart recovers the original coefficients. -/
theorem kahlerTwoForm_chart (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) :
    (kahlerTwoForm w).eval₂ (e.val.symm z)
      (mfderiv J J e.val.symm z u) (mfderiv J J e.val.symm z v) = w.val e z ![u, v] := by
  rw [SmoothBundleForm.eval₂_apply]
  exact tangentTwoForm_chart w e hz u v

/-- Closedness transfers from the chart equations to the manifold exterior derivative. -/
theorem isClosed_kahlerTwoForm : (kahlerTwoForm w).IsClosed := by
  rw [SmoothForm.isClosed_def]
  funext x
  change mextDeriv (tangentTwoForm w) x = 0
  rw [mextDeriv_def, ModelWithCorners.range_eq_univ, extDerivWithin_univ,
    (tangentTwoForm_inChartAt w x).extDeriv_eq]
  exact (w.property.2.1 (achart V x) _ ((chartAt V x).map_source (mem_chart_source _ _))).2.1

variable {w}

/-- Positivity on each vector and its rotation supplies fiberwise nondegeneracy. -/
theorem IsPositiveForm.isSymplectic_kahlerTwoForm (hw : IsPositiveForm w) :
    (kahlerTwoForm w).IsSymplectic := by
  refine ⟨isClosed_kahlerTwoForm w, SmoothTwoForm.isNondegenerate_iff_separatingLeft.mpr ?_⟩
  intro x u hu
  by_contra h
  have hp := hw (achart V x) _ ((chartAt V x).map_source (mem_chart_source _ _)) u h
  let v : V := u
  exact hp.ne' ((kahlerTwoForm_eval₂ w x u (Complex.I • v)).symm.trans (hu _))

end LeanGeometry.Kahler
