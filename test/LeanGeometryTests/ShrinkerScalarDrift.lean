module

import LeanGeometry.Bridges.Kahler.ShrinkerScalarDrift
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Matrix
open scoped Manifold ContDiff

example {F : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (g : LinearMap.BilinForm ℝ F) (hg : g.IsSymm) (hp : g.toQuadraticMap.PosDef)
    (A : Module.End ℝ F) (hA : ∀ p q, g (A p) q = g p (A q)) :
    LinearMap.trace ℝ F A ^ 2 ≤
      (Module.finrank ℝ F : ℝ) * LinearMap.trace ℝ F (A * A) :=
  sq_trace_le_finrank_mul_trace_mul_self g hg hp A hA

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

variable {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

-- No connectivity is required for the differential Hamilton identity.
example (hw : IsPositiveForm w) (he : hw.ricci + ddC n X f = a • w)
    (hA : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z) :
    IsLocallyConstant (fun x ↦ hw.gradientSq f x + 2 * hw.scalar x - 2 * a * f x) :=
  hw.isLocallyConstant_hamilton he hA

example (hw : IsPositiveForm w) : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ hw.scalar :=
  hw.scalar_contMDiff

noncomputable example (hw : IsPositiveForm w) : FunR := hw.realScalar

example (hw : IsPositiveForm w) (x : X) : hw.realScalar x = 2 * hw.scalar x :=
  hw.realScalar_apply x

example (hw : IsPositiveForm w) (p : FunR) (c : ℝ) (x : X) :
    hw.driftLaplacian f (c • p) x = c * hw.driftLaplacian f p x :=
  hw.driftLaplacian_smul f p c x

example (hw : IsPositiveForm w) (p : FunR) (hp : IsLocallyConstant (p : X → ℝ)) (x : X) :
    hw.driftLaplacian f p x = 0 :=
  hw.driftLaplacian_eq_zero_of_isLocallyConstant f p hp x

example (hw : IsPositiveForm w) (b : FunR) (hb : IsLocallyConstant (b : X → ℝ))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    hw.chartGradient (f - b) e z = hw.chartGradient f e z :=
  hw.chartGradient_sub_of_isLocallyConstant f b hb e hz

noncomputable example (hw : IsPositiveForm w) (e : Chart n X) (y : E) : Module.End ℝ E :=
  hw.chartRealRicci e y

example (hw : IsPositiveForm w) (e : Chart n X) (y v : E) :
    hw.chartRealRicci e y v =
      T (((metricMatrix w e (S y))⁻¹ * metricMatrix hw.ricci e (S y)) *ᵥ S v) :=
  hw.chartRealRicci_apply e y v

example (hw : IsPositiveForm w) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (p q : E) :
    chartRealMetric w e y (hw.chartRealRicci e y p) q = chartRealMetric hw.ricci e y p q :=
  hw.chartRealRicci_pairing e hy p q

example (hw : IsPositiveForm w) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    LinearMap.trace ℝ E (hw.chartRealRicci e y) = hw.realScalar (e.val.symm (S y)) :=
  hw.chartRealRicci_trace e hy

example (hw : IsPositiveForm w) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    let P := hw.chartRealRicci e y
    hw.realScalar (e.val.symm (S y)) ^ 2 ≤ 2 * n * LinearMap.trace ℝ E (P * P) :=
  hw.sq_realScalar_le e hy

example (hw : IsPositiveForm w) (he : hw.ricci + ddC n X f = a • w)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    (ha : DifferentiableAt ℂ (hw.chartGradient f e) (S y)) :
    hw.chartRealRicci e y = a • (1 : Module.End ℝ E) -
      (chartRealCovDeriv w e (hw.chartRealGradient f e) y).toLinearMap :=
  hw.chartRealRicci_eq_sub_hessian he e hy ha

variable [T3Space X]

-- No curvature sign, dimension, potential normalization or connectedness assumptions.
example (hs : IsKahlerRicciShrinker w f a)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    let P := hs.positive.chartRealRicci e y
    let x := e.val.symm (S y)
    hs.positive.driftLaplacian f hs.positive.realScalar x =
      2 * a * hs.positive.realScalar x - 2 * LinearMap.trace ℝ E (P * P) :=
  hs.driftLaplacian_realScalar_eq e hy

example (hs : IsKahlerRicciShrinker w f a) (x : X) :
    (n : ℝ) * hs.positive.driftLaplacian f hs.positive.realScalar x ≤
      2 * n * a * hs.positive.realScalar x - hs.positive.realScalar x ^ 2 :=
  hs.driftLaplacian_realScalar_le x

assert_no_sorry LeanGeometry.Kahler.sq_trace_le_finrank_mul_trace_mul_self
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.isLocallyConstant_hamilton
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.scalar_contMDiff
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.realScalar
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.realScalar_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.driftLaplacian_smul
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.driftLaplacian_eq_zero_of_isLocallyConstant
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartGradient_sub_of_isLocallyConstant
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealRicci
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealRicci_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealRicci_pairing
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealRicci_trace
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.sq_realScalar_le
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealRicci_eq_sub_hessian
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.driftLaplacian_realScalar_eq
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.driftLaplacian_realScalar_le
