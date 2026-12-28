module

import LeanGeometry.Bridges.Kahler.MixedRepresentative
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Filter Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms (n + 1) X)}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "J" => realEuclideanModel (n + 1)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w)
    (B : Fin n → ↥(closedForms (n + 1) X))
    (hB : ∀ i (e : Chart (n + 1) X) z, z ∈ e.val.target → (metricMatrix (B i) e z).PosSemidef)
    {U : Set X} (hU : IsOpen U) (ψ g : X → ℝ)
    (ha : letI : MeasurableSpace X := borel X
      ψ =ᵐ[μ(w,hw).restrict U] g)
    (hg : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target → e.val.symm z ∈ U →
      ContDiffAt ℝ ∞ (g ∘ e.val.symm) z ∧ localDDC (g ∘ e.val.symm) z = w.val e z)
    (t : FunR) (ht : HasCompactSupport t) (hs : tsupport t ⊆ U) :
    (∫ x, ψ x * mixedDensity w (Fin.cons (ddC _ X t) B) x ∂μ(w,hw)) =
      ∫ x, t x * mixedDensity w (Fin.cons w B) x ∂μ(w,hw) := by
  exact hw.integral_mixed_of_representative B hB hU ψ g ha hg t ht hs

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_mixed_of_representative
