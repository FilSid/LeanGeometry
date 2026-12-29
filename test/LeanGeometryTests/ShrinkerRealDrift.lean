module

import LeanGeometry.Bridges.Kahler.ShrinkerRealDrift
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler

open KAWA Bundle Manifold Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

example
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (a : M) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) a)
    {U : (p : M) → TangentSpace I p} (hU : MDiffAt (T% U) x) :
    leviCivitaConnection g U x = chartLeviCivita g a U x :=
  leviCivitaConnection_eq_chartLeviCivita g a hx hU

assert_no_sorry LeanGeometry.Kahler.leviCivitaConnection_eq_chartLeviCivita

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (u : FunR)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w) (x : X) :
    gradientFun g u x = hw.scaledGradientField 1 u x :=
  hw.gradientFun_eq_scaledGradientField u hg x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientFun_eq_scaledGradientField

example (hw : IsPositiveForm w) (f u : FunR)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w) (x : X) :
    hw.gradientPair f u x = g.inner x (gradientFun g f x) (gradientFun g u x) :=
  hw.gradientPair_eq_inner_gradientFun f u hg x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientPair_eq_inner_gradientFun

example (hw : IsPositiveForm w)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w)
    (a : X) {x : X} (hx : x ∈ (chartAt V a).source)
    {U : (p : X) → TangentSpace J p}
    (hU : MDifferentiableAt J ((J).prod 𝓘(ℝ, E)) (fun p ↦ TotalSpace.mk' E p (U p)) x)
    (v : TangentSpace J x) :
    leviCivitaConnection g U x v =
      trivFromE J a x (chartRealCovDeriv w (achart V a)
        (chartESectionRepr a U ∘ (extChartAt J a).symm) (extChartAt J a x)
        (trivToE J a x v)) :=
  hw.leviCivitaConnection_eq_chartRealCovDeriv hg a hx hU v

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.leviCivitaConnection_eq_chartRealCovDeriv

example (hw : IsPositiveForm w)
    (f u : FunR) {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w) (x : X) :
    hw.driftLaplacian f u x = laplacian (leviCivitaConnection g) g u x -
      g.inner x (gradientFun g f x) (gradientFun g u x) :=
  hw.driftLaplacian_eq_laplacian_sub_inner f u hg x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.driftLaplacian_eq_laplacian_sub_inner
