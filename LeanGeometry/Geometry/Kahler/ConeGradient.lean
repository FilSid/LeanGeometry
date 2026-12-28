module

public import LeanGeometry.Geometry.Kahler.RicciDensity
public import LeanGeometry.Geometry.Kahler.KahlerDual
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Kähler gradients on the regular locus

The usual real gradient is twice the vector dual to dᶜf under the
conventions of KAWA. This extends the compact gradient calculation in
`KahlerDual` to noncompact complex manifolds. All chart formulas refer
to points in the chart target.
-/

public section

namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA ContinuousAlternatingMap Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Contraction with a positive real (1,1)-form is an isomorphism.
Only pointwise positivity and finite dimension enter the argument. -/
theorem contraction_invertible (hw : IsPositiveForm w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) : (w.val e z).curryLeft.IsInvertible := by
  let L := (w.val e z).curryLeft
  have hi : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hn
    exact (hw e z hz v hn).ne' (DFunLike.congr_fun hv ![Complex.I • v])
  let q : (V →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (V [⋀^Fin 1]→L[ℝ] ℝ) := ofSubsingletonLIE (0 : Fin 1)
  let : FiniteDimensional ℝ (V [⋀^Fin 1]→L[ℝ] ℝ) := Module.Finite.equiv q.toLinearEquiv
  have hr : Module.finrank ℝ V = Module.finrank ℝ (V [⋀^Fin 1]→L[ℝ] ℝ) := by
    let r : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    rw [← q.toLinearEquiv.finrank_eq, ← r.finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- Real metric gradient in the chart e, evaluated on its target. -/
@[expose] noncomputable def chartGradient (_hw : IsPositiveForm w) (f : FunR)
    (e : Chart n X) (z : V) : V :=
  (2 : ℝ) • (w.val e z).curryLeft.inverse ((globalDC n X f).val e z)

theorem chartGradient_eq_kahlerDual [T2Space X] [CompactSpace X] (hw : IsKahler w)
    (f : FunR) (e : Chart n X) (z : V) :
    (iff_isKahler.mpr hw).chartGradient f e z =
      (2 : ℝ) • kahlerDual hw (globalDC n X f) e z := rfl

private theorem contraction (hw : IsPositiveForm w) (f : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    (w.val e z).curryLeft (hw.chartGradient f e z) = (2 : ℝ) • (globalDC n X f).val e z := by
  rw [chartGradient, map_smul, (hw.contraction_invertible e hz).self_apply_inverse]

/-- Characterization by g(∇f,v) = df(v) for every tangent vector. -/
theorem chartGradient_pairing (hw : IsPositiveForm w) (f : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (v : V) :
    w.val e z ![hw.chartGradient f e z, Complex.I • v] = fderiv ℝ (f ∘ e.val.symm) z v := by
  have h : w.val e z ![hw.chartGradient f e z, Complex.I • v] =
      2 * (globalDC n X f).val e z ![Complex.I • v] :=
    DFunLike.congr_fun (hw.contraction f e hz) ![Complex.I • v]
  rw [h, globalDC_apply f e hz, Matrix.cons_val_zero, smul_smul, Complex.I_mul_I,
    neg_one_smul, map_neg]
  linarith

theorem chartGradient_smooth (hw : IsPositiveForm w) (f : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (hw.chartGradient f e) z := by
  have hC : ContDiff ℝ ∞ (fun a : V [⋀^Fin 2]→L[ℝ] ℝ ↦ a.curryLeft) :=
    LinearIsometry.contDiff (𝕜 := ℝ) (E := V [⋀^Fin 2]→L[ℝ] ℝ)
      (F := V →L[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ) (curryLeftLI (n := 1))
  have hd := hC.contDiffAt.comp z (w.property.2.1 e z hz).1
  exact (((hw.contraction_invertible e hz).contDiffAt_map_inverse.comp z hd).clm_apply
    ((globalDC n X f).property.2.1 e z hz)).const_smul (2 : ℝ)

/-- Holomorphic transition law for the real metric gradient. -/
theorem chartGradient_change (hw : IsPositiveForm w) (f : FunR) (e q : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ q.val.source) :
    fderiv ℂ (q.val ∘ e.val.symm) z (hw.chartGradient f e z) =
      hw.chartGradient f q (q.val (e.val.symm z)) := by
  apply (hw.contraction_invertible q (q.val.map_source hx)).injective
  rw [hw.contraction f q (q.val.map_source hx)]
  have hi := chartTransition_invertible e q (e.val.symm z) (e.val.map_target hz) hx
  rw [e.val.right_inv hz] at hi
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  obtain ⟨p,hp⟩ := hi.surjective (v 0)
  have hv : fderiv ℂ (q.val ∘ e.val.symm) z ∘ ![p] = v := by
    funext i
    fin_cases i
    exact hp
  have h : w.val e z ![hw.chartGradient f e z,p] = 2 * (globalDC n X f).val e z ![p] :=
    DFunLike.congr_fun (hw.contraction f e hz) ![p]
  rw [w.property.2.2 e q z hz hx, (globalDC n X f).property.2.2 e q z hz hx, hv, hp] at h
  have hv' : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  conv_lhs => rw [hv']
  exact h

/-- Real squared gradient length, computed in the preferred holomorphic chart. -/
@[expose] noncomputable def gradientSq (hw : IsPositiveForm w) (f : FunR) (x : X) : ℝ :=
  let e : Chart n X := achart V x
  let v := hw.chartGradient f e (e.val x)
  w.val e (e.val x) ![v, Complex.I • v]

theorem gradientSq_apply (hw : IsPositiveForm w) (f : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    hw.gradientSq f (e.val.symm z) =
      w.val e z ![hw.chartGradient f e z, Complex.I • hw.chartGradient f e z] := by
  let q : Chart n X := achart V (e.val.symm z)
  have hx : e.val.symm z ∈ q.val.source := mem_chart_source _ _
  rw [w.property.2.2 e q z hz hx, map_smul, hw.chartGradient_change f e q hz hx]
  rfl

theorem gradientSq_continuous (hw : IsPositiveForm w) (f : FunR) : Continuous (hw.gradientSq f) := by
  rw [continuous_iff_continuousAt]
  intro x
  let e : Chart n X := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hd := ((smooth_in_chart f e hz).fderiv_right (m := ∞) (by simp)).clm_apply
    (hw.chartGradient_smooth f e hz)
  apply (hd.continuousAt.comp (e.val.continuousAt hx)).congr
  filter_upwards [e.val.open_source.eventually_mem hx] with y hy
  change fderiv ℝ (f ∘ e.val.symm) (e.val y) (hw.chartGradient f e (e.val y)) = _
  rw [← hw.chartGradient_pairing f e (e.val.map_source hy),
    ← hw.gradientSq_apply f e (e.val.map_source hy), e.val.left_inv hy]

theorem gradientSq_nonneg (hw : IsPositiveForm w) (f : FunR) (x : X) : 0 ≤ hw.gradientSq f x := by
  let e : Chart n X := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  by_cases hv : hw.chartGradient f e (e.val x) = 0
  · change 0 ≤ w.val e _ ![hw.chartGradient f e (e.val x), _]
    rw [hv, (w.val e (e.val x)).map_coord_zero (0 : Fin 2) rfl]
  exact (hw e _ (e.val.map_source hx) _ hv).le

theorem gradientSq_eq_zero_iff (hw : IsPositiveForm w) (f : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    hw.gradientSq f (e.val.symm z) = 0 ↔ fderiv ℝ (f ∘ e.val.symm) z = 0 := by
  rw [hw.gradientSq_apply f e hz]
  constructor
  · intro h
    have hv : hw.chartGradient f e z = 0 := Classical.byContradiction fun hn ↦ (hw e z hz _ hn).ne' h
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [← hw.chartGradient_pairing f e hz, hv]
    exact (w.val e z).map_coord_zero (0 : Fin 2) rfl
  · intro h
    rw [hw.chartGradient_pairing f e hz, h]
    rfl

end LeanGeometry.Kahler.IsPositiveForm
