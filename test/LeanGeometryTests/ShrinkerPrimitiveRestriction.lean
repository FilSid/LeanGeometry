module

import LeanGeometry.Bridges.Kahler.PrimitiveRestriction
import Mathlib.Util.AssertNoSorry

/-! # Two slices of the same potential -/

open LeanGeometry.Kahler
open Filter MeasureTheory TopologicalSpace Set KAWA Matrix Complex
open scoped Distributions Topology Manifold ContDiff ComplexOrder

variable {m n : ℕ}
local notation "W" => (Fin m → ℂ)
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin m)
local notation "q" => euclideanModelEquiv m
local notation "Mat" => Matrix (Fin m) (Fin m) ℂ

example {D : Opens E} {A : E → Mat} {g : W → ℝ}
    (hA : ∀ x ∈ D, (A x).IsHermitian)
    (hg : ∀ x ∈ D, ContDiffAt ℝ 2 g ((euclideanModelEquiv m).symm x))
    (hw : ∀ v : W, let L := fun x ↦ 2 * (star v ⬝ᵥ (A x *ᵥ v)).re
      LocallyIntegrableOn L D volume ∧ ∀ φ : 𝓓(D, ℝ),
        (∫ x, weakLevi φ (q v) x * g ((euclideanModelEquiv m).symm x)) = ∫ x, φ x * L x) :
    A =ᵐ[volume.restrict D] fun x ↦
      leviMatrix (fderiv ℝ (fderiv ℝ g) ((euclideanModelEquiv m).symm x)) := by
  exact ae_eq_leviMatrix_of_test hA hg hw

assert_no_sorry LeanGeometry.Kahler.ae_eq_leviMatrix_of_test

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    {a : ℝ} (ha : 0 < a) {U : ℝ → X → ℝ} {g : X → ℝ}
    (hU : TendstoLocallyUniformly U g atTop)
    (hd : ∀ (s : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ u v,
        Real.exp (-2 * a * s) * pullbackPairing w (Φ s) e z u v =
          Real.exp (-2 * a * s) * w.val e z ![u,v] + localDDC (U s ∘ e.val.symm) z ![u,v])
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (D : Opens E) (e r : Chart n X) (P R : W → V)
    (hP : ∀ y ∈ D, P ((euclideanModelEquiv m).symm y) ∈ e.val.target ∧
      ContDiffAt ℂ 2 P ((euclideanModelEquiv m).symm y))
    (hR : ∀ y ∈ D, R ((euclideanModelEquiv m).symm y) ∈ r.val.target ∧
      ContDiffAt ℂ 2 R ((euclideanModelEquiv m).symm y))
    (heq : ∀ y ∈ D, g (e.val.symm (P ((euclideanModelEquiv m).symm y))) =
      g (r.val.symm (R ((euclideanModelEquiv m).symm y)))) :
    let A e z := limUnder atTop (rescaledMetricMatrix w Φ a e z)
    let T (e : Chart n X) (P : W → V) (y : E) :=
      let z := (euclideanModelEquiv m).symm y
      let J := LinearMap.toMatrix' (fderiv ℂ P z).toLinearMap
      Jᴴ * A e (P z) * J
    T e P =ᵐ[volume.restrict D] T r R :=
  ae_eq_pullbacks_of_eqOn w Φ ha hU hd hm D e r P R hP hR heq

assert_no_sorry LeanGeometry.Kahler.ae_eq_pullbacks_of_eqOn
