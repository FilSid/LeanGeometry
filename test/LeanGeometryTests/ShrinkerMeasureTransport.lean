module

import LeanGeometry.Bridges.Kahler.ShrinkerMeasureTransport
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Filter Set
open Real (exp)
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive a h)

example (hw : IsPositiveForm w)
    (he : hw.ricci + ddC n X f = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (b s : ℝ) (p : FunR) (hp : ∀ x, p x = 2 * exp (-2 * a * s) * (∫ t in 0..s, f (Φ t x) + b))
    (r : ℕ) :
    letI : MeasurableSpace X := borel X
    let A := exp (-2 * a * s) • w + ddC n X p
    (∀ (e : Chart n X) z, z ∈ e.val.target → metricMatrix A e z =
      rescaledMetricMatrix w Φ a e z s) ∧
    ∃ hA : IsPositiveForm A, ENNReal.ofReal (exp (2 * a * r * s)) • μ(A,hA) =
      μ(w,hw).withDensity (fun x ↦ ENNReal.ofReal (hw.scalarTransport Φ (a * r) s x)) :=
  hw.volume_eq_scalarTransport_of_primitive he Φ hγ hreg b s p hp r

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.volume_eq_scalarTransport_of_primitive
