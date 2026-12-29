module

import LeanGeometry.Bridges.Kahler.ShrinkerMeasureFlow
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA MeasureTheory Filter Set
open Real (exp)
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff Manifold ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive a h)

example (hw : IsPositiveForm w)
    (he : hw.ricci + ddC n X f = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (r : ℕ) (s : ℝ) :
    letI : MeasurableSpace X := borel X
    let ε := exp (-2 * a * s)
    μ(w,hw).withDensity (fun x ↦ ENNReal.ofReal (hw.scalarTransport Φ (a * r) s x)) =
      ENNReal.ofReal ((ε ^ r)⁻¹ * ε ^ n) • μ(w,hw).map (Φ (-s)) :=
  hw.withDensity_scalarTransport_eq_map he Φ hγ hreg r s

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.withDensity_scalarTransport_eq_map

example (hw : IsPositiveForm w)
    (he : hw.ricci + ddC n X f = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    {Y : Type*} [TopologicalSpace Y] {π : X → Y} (hπ : Continuous π)
    (Ψ : Flow ℝ Y) (heq : ∀ t x, π (Φ t x) = Ψ t (π x))
    {S : Set Y} (hS : @MeasurableSet Y (borel Y) S) (hinv : IsInvariant Ψ S)
    {d r : ℕ} (hn : n = d + r) (s : ℝ) :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace Y := borel Y
    let M := μ(w,hw)
    let ρ := fun x ↦ ENNReal.ofReal (hw.scalarTransport Φ (a * r) s x)
    ((M.withDensity ρ).map π).restrict S =
      ENNReal.ofReal (exp (-2 * a * d * s)) • ((M.map π).restrict S).map (Ψ (-s)) :=
  hw.map_scalarTransport_eq_of_equivariant he Φ hγ hreg hπ Ψ heq hS hinv hn s

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.map_scalarTransport_eq_of_equivariant
