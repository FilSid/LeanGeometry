module

import LeanGeometry.Bridges.Kahler.PrimitiveFibers
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {w : ↥(closedForms n X)}
local notation "Vec" => (Fin n → ℂ)
local notation "SmoothR" => C^∞⟮𝓘(ℝ, Vec), X; ℝ⟯

open Matrix MeasureTheory Filter Set
open scoped Topology ComplexOrder
attribute [local instance] realEuclideanModel_manifold
variable [T3Space X] [PreconnectedSpace X] {a : ℝ} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
  {d r m : ℕ} {Y : Type*} [TopologicalSpace Y] {π : X → Y} {i : Y → Fin m → ℂ}

example (hs : IsKahlerRicciShrinker w f a)
    (hRic : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : Vec,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hflow : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (hproper : IsProperMap π) (honto : Function.Surjective π) (hinc : Continuous i)
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hfull : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      π ((euclideanChart e).symm y) ∈ regularValues n d π i)
    (hconn : ∀ y ∈ regularValues n d π i, IsPreconnected (π ⁻¹' {y}))
    (hlower : 0 < d → ∀ (e : Chart n X) z, z ∈ e.val.target →
      π (e.val.symm z) ∈ regularValues n d π i → ∃ C > (0 : ℝ), ∀ (v : Vec) (t : ℝ), 0 ≤ t →
        ‖fderiv ℂ ((i ∘ π) ∘ e.val.symm) z v‖ ^ 2 ≤
          C * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re)
    (hconc : 0 < d → HasConcaveProjectionDensities hs.positive
      (hs.positive.scalarTransport Φ (a * r)) π i d)
    (hp : ∃ (e : Chart n X) (z : Vec), z ∈ e.val.target ∧
      ∀ v : Vec, v ≠ 0 → 0 < hs.positive.ricci.val e z ![v, Complex.I • v]) :
    CompactSpace X :=
  hs.compactSpace_of_regular_fibers hRic Φ hflow σ hproper honto hinc hhol hfull hconn hlower hconc hp

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.compactSpace_of_regular_fibers
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.horizontalVolumeEquality_of_regular_fibers
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradient_flow_eq

example (hs : IsKahlerRicciShrinker w f a)
    (hRic : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : Vec,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hflow : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (hproper : IsProperMap π) (honto : Function.Surjective π) (hinc : Continuous i)
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hfull : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      π ((euclideanChart e).symm y) ∈ regularValues n d π i)
    (hconn : ∀ y ∈ regularValues n d π i, IsPreconnected (π ⁻¹' {y}))
    (hlower : 0 < d → ∀ (e : Chart n X) z, z ∈ e.val.target →
      π (e.val.symm z) ∈ regularValues n d π i → ∃ C > (0 : ℝ), ∀ (v : Vec) (t : ℝ), 0 ≤ t →
        ‖fderiv ℂ ((i ∘ π) ∘ e.val.symm) z v‖ ^ 2 ≤
          C * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re)
    (hconc : 0 < d → HasConcaveProjectionDensities hs.positive
      (hs.positive.scalarTransport Φ (a * r)) π i d) :
    ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      let z := (euclideanModelEquiv n).symm y
      ∃ (J : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin d) (Fin d) ℂ),
        Function.Injective J.mulVec ∧
        let L := limUnder atTop (rescaledMetricMatrix w Φ a e z)
        let A := (Jᴴ * metricMatrix w e z * J).submatrix σ.symm σ.symm
        (Jᴴ * L * J).submatrix σ.symm σ.symm = fromBlocks B 0 0 0 ∧
        A.det.re = A.toBlocks₂₂.det.re * B.det.re :=
  hs.horizontalVolumeEquality_of_regular_fibers hRic Φ hflow σ hproper honto hinc hhol hfull hconn hlower hconc

omit [T3Space X] [PreconnectedSpace X] in
example [T2Space X] (hw : IsPositiveForm w) (Φ Ψ : Flow ℝ X)
    (h₁ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (h₂ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Ψ t x) univ) :
    Φ = Ψ :=
  hw.gradient_flow_eq f Φ Ψ h₁ h₂
