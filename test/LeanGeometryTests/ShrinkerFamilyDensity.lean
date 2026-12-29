module

import LeanGeometry.Bridges.Kahler.ShrinkerFamilyDensity
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter Set Function Matrix MeasureTheory
open scoped ContDiff Manifold Topology TensorProduct

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V(" j ")" => (Fin j → ℂ)
local notation "E(" j ")" => EuclideanSpace ℂ (Fin j)
local notation "I(" j ")" => 𝓘(ℂ, V(j))

example
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {π : X → V(d)} (hm : ContMDiff I(n) I(d) ω π) (rate : Fin d → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ (π ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * π (e.val.symm z) j)
    {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace V(r) N] [IsManifold I(r) ω N] {b : ↥(closedForms r N)}
    (hb : IsPositiveForm b) (P : V(n) ≃L[ℂ] (V(d) × V(r))) (T : V(d) × N ≃ₜ X)
    (hbase : ∀ y x, π (T (y,x)) = y)
    (hT : ContMDiff (I(d).prod I(r)) I(n) ω T)
    (hTi : ContMDiff I(n) (I(d).prod I(r)) ω T.symm) :
      ∃ m : V(d) → ℝ, ContDiff ℝ ∞ m ∧ (∀ y, 0 < m y) ∧
        (letI : MeasurableSpace X := borel X
         letI := hs.complete.sigmaCompactSpace
         (hs.positive.measureOfVolume hs.positive.volume).map (euclideanModelEquiv d ∘ π) =
           (volume : Measure E(d)).withDensity
             (fun p ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm p)))) ∧
        (∀ y v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v, Complex.I • v])) ∧
        (∀ t y, m (diagonalFlow (fun j ↦ Complex.I * (rate j : ℂ)) t y) = m y) ∧
        (∀ (α B : ℝ), 0 < B → ∀ y,
          let h := logDiagonalFlowDensity m rate α B y
          ConcaveOn ℝ (Ici 0) h ∧ ((∃ l, ∀ t ≥ 0, l ≤ h t) →
            MonotoneOn h (Ici 0) ∧ ∀ t ≥ 0, 0 ≤ deriv h t)) ∧
        HasConcaveProjectionDensities hs.positive
          (hs.positive.scalarTransport Φ (a * r)) π id d ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ y, ∃ E : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage (fun p ↦ T (y,p))),
            (∀ (e : Chart r N) p, p ∈ e.val.source →
              (E 1).val p = canonicalFrame e.val p ⊗ₜ[ℂ]
                anticanonicalFrame (directFamilyChart P T.toOpenPartialHomeomorph e) (T (y,p))) ∧
            ∀ Γ : PositiveVolume r N,
              letI : MeasurableSpace N := borel N
              let H := fun p ↦ anticanonicalNormSq hs.positive.volume Γ p (T (y,p)) ((E 1).val p)
              Integrable H (hb.measureOfVolume Γ) ∧
                m y = C * ∫ p, H p ∂hb.measureOfVolume Γ :=
  hs.exists_density_of_trivialization hR Φ hγ hm rate hRate hb P T hbase hT hTi

assert_no_sorry IsKahlerRicciShrinker.exists_density_of_trivialization
