module

import LeanGeometry.Bridges.Kahler.PrimitiveSlice
import Mathlib.Util.AssertNoSorry

/-! # Pulling the pointwise tensor limit back to a slice of arbitrary dimension -/

open LeanGeometry.Kahler
open Filter MeasureTheory TopologicalSpace Set KAWA Real Matrix
open scoped Distributions Topology Manifold ContDiff ComplexOrder

variable {m n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "W" => (Fin m → ℂ)
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin m)
local notation "q" => euclideanModelEquiv m

example (w : ↥(closedForms n X)) (e : Chart n X)
    {P : W → V} {x : W} (he : P x ∈ e.val.target) (hP : ContDiffAt ℂ 2 P x) (v : W) :
    ContinuousAt (fun z ↦ let u := fderiv ℂ P z v
      w.val e (P z) ![u,Complex.I • u]) x :=
  continuousAt_slice_pairing w e he hP v

assert_no_sorry LeanGeometry.Kahler.continuousAt_slice_pairing

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    {a : ℝ} (ha : 0 < a) {U : ℝ → X → ℝ} {g : X → ℝ}
    (hU : TendstoLocallyUniformly U g atTop) (e : Chart n X)
    (hd : ∀ (s : ℝ) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ u v,
        exp (-2 * a * s) * pullbackPairing w (Φ s) e z u v =
          exp (-2 * a * s) * w.val e z ![u,v] + localDDC (U s ∘ e.val.symm) z ![u,v])
    (hm : ∀ z, z ∈ e.val.target → ∀ v : V,
      let H (t : ℝ) := exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (D : Opens E) (P : W → V) (hP : ∀ y ∈ D,
      P ((euclideanModelEquiv m).symm y) ∈ e.val.target ∧
        ContDiffAt ℂ 2 P ((euclideanModelEquiv m).symm y)) (v : W) :
    let A z := limUnder atTop (rescaledMetricMatrix w Φ a e z)
    let L (y : E) := let x := (euclideanModelEquiv m).symm y
      let u := fderiv ℂ P x v
      2 * (star u ⬝ᵥ (A (P x) *ᵥ u)).re
    LocallyIntegrableOn L D volume ∧ ∀ η : 𝓓(D, ℝ),
      (∫ y, weakLevi η (q v) y * g (e.val.symm (P ((euclideanModelEquiv m).symm y)))) =
        ∫ y, η y * L y :=
  weakLevi_limit_comp_holomorphic w Φ ha hU e hd hm D P hP v

assert_no_sorry LeanGeometry.Kahler.weakLevi_limit_comp_holomorphic
