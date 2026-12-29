module

import LeanGeometry.Bridges.Kahler.ShrinkerRadialMeasure
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open Real (exp)
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Distributions Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d
local notation "μ(" Z "," a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := Z) (realMetricOfPositive a h)

example
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {π : X → V(d)} (hd : d ≤ n) (hπ : IsProperMap π) (ho : Function.Surjective π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (π ∘ e.val.symm) z)
    (hr : regularValues n d π id = univ) (hC : ∀ y, IsPreconnected (π ⁻¹' {y}))
    (rate : Fin d → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ (π ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * π (e.val.symm z) j)
    (heq : ∀ t x, π (Φ t x) = diagonalFlow (fun j ↦ (rate j : ℂ)) t (π x))
    {c : ℝ} (hRad : TendstoLocallyUniformly
      (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + c))
      (fun x ↦ (a / 2) * ∑ j, ‖π x j‖ ^ 2) atTop)
    (hlog : HasConcaveProjectionDensities hs.positive
      (hs.positive.scalarTransport Φ (a * (n - d : ℕ))) π id d) :
    letI : MeasurableSpace X := borel X
    letI := hs.complete.sigmaCompactSpace
    let M := μ(X,w,hs.positive)
    let ν := M.map π
    let Ψ := diagonalFlow (fun j ↦ (rate j : ℂ))
    let H := fun y : V(d) ↦ (a / 2) * ∑ j, ‖y j‖ ^ 2
    (∀ s : ℝ, ν = ENNReal.ofReal (exp (-2 * a * d * s)) • ν.map (Ψ (-s))) ∧
    ∃ (b : ℝ) (p : ℝ → FunR) (T : Finset (Fin n)), T.card = d ∧
      (∀ t x, p t x = 2 * exp (-2 * a * t) * (∫ s in 0..t, f (Φ s x) + b)) ∧
      TendstoLocallyUniformly (fun t x ↦ p t x) (fun x ↦ H (π x) / a) atTop ∧
      (∀ s ≥ 0, let A := exp (-2 * a * s) • w + ddC n X (p s)
        let k := ENNReal.ofReal (exp (2 * a * (n - d : ℕ) * s))
        (∀ (e : Chart n X) z, z ∈ e.val.target →
          metricMatrix A e z = rescaledMetricMatrix w Φ a e z s) ∧
        ∃ hA : IsPositiveForm A, k • (μ(X,A,hA).map π) = ν ∧
          k • μ(X,A,hA) = M.withDensity (fun x ↦ ENNReal.ofReal
            (hs.positive.scalarTransport Φ (a * (n - d : ℕ)) s x))) ∧
      ∀ (g : OpenPartialHomeomorph V(d) V(d)) (B : Opens E) (e : Chart n X) (R : V(d) → V(n)),
        (∃ y δ, 0 < δ ∧ (B : Set E) = Metric.ball y δ) →
        (∀ y ∈ B, let z := (euclideanModelEquiv d).symm y
          z ∈ g.target ∧ g.symm z ∈ regularValues n d π id ∧ IsEmbeddedChartAt id g (g.symm z) ∧
          R z ∈ e.val.target ∧ ContDiffAt ℂ ω R z ∧ π (e.val.symm (R z)) = g.symm z) →
        let β := fun y : E ↦
          let z := (euclideanModelEquiv d).symm y
          let J := LinearMap.toMatrix' (fderiv ℂ R z).toLinearMap
          Jᴴ * limUnder atTop (rescaledMetricMatrix w Φ a e (R z)) * J
        let h := fun y : E ↦ H (g.symm ((euclideanModelEquiv d).symm y)) / a
        let ρ := volume.restrict (B : Set E)
        (∀ y ∈ B, (β y).PosDef) ∧
        (∀ v : V(d), let L := fun y ↦ 2 * (star v ⬝ᵥ (β y *ᵥ v)).re
          LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
            (∫ y, weakLevi η (q v) y * h y) = ∫ y, η y * L y) ∧
        ∃ U : Opens X, (∀ x, x ∈ U ↔ π x ∈ g.source ∧ q (g (π x)) ∈ B) ∧
          ∃ (hU : Nonempty U) (hσ : SigmaCompactSpace U),
          letI := hU
          letI := hσ
          letI : MeasurableSpace U := borel U
          let u := fun x : U ↦ g (π x.val)
          ∃ hu : ∀ (j : Chart n U) z, z ∈ j.val.target → ContDiffAt ℂ ω (u ∘ j.val.symm) z,
            let W := restrictClosed w U
            let Q := ∑ j, ddC n U (smoothProjectionSq u hu j)
            let μ₀ := μ(U,W,positive_restrictClosed hs.positive U)
            ∃ V_F : ℝ, 0 < V_F ∧
              (∀ y ∈ B,
                let v := (euclideanModelEquiv d).symm y
                let F := {x : U // g (π x.val) = v}
                Set.range (fun x : F ↦ x.val.val) = π ⁻¹' {g.symm v} ∧
                ∃ (atlas : ChartedSpace V(n - d) F) (hK : CompactSpace F), letI := atlas
                  letI := hK
                  ∃ hF : IsManifold 𝓘(ℂ, V(n - d)) ω F, letI := hF
                    ConnectedSpace F ∧ ∃ (b : ↥(closedForms (n - d) F)) (hb : IsPositiveForm b),
                      (∀ (e : Chart (n - d) F) (j : Chart n U) t,
                        t ∈ e.val.target → (e.val.symm t).val ∈ j.val.source →
                        ContDiffAt ℂ ω (fun z ↦ j.val (e.val.symm z).val) t ∧
                        Function.Injective (fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t) ∧
                        ∀ u s, b.val e t ![u,s] =
                          (restrictClosed w U).val j (j.val (e.val.symm t).val)
                            ![fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t u,
                              fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t s]) ∧
                      (hb.measureOfVolume hb.volume) univ = ENNReal.ofReal V_F) ∧
              (μ₀.withDensity (fun x ↦ ENNReal.ofReal (horizontalMixedDensity W Q W T x))).map
                (q ∘ u) = ENNReal.ofReal (2 ^ d * V_F) • ρ ∧
              let D := g.source ∩ g ⁻¹' ((euclideanModelEquiv d) ⁻¹' (B : Set _))
              ν.restrict D =
                (ρ.withDensity (fun y ↦ ENNReal.ofReal (2 ^ d * V_F * (β y).det.re))).map
                  (g.symm ∘ (euclideanModelEquiv d).symm) :=
  hs.measure_eq_of_radial_limit hR Φ hγ hd hπ ho hh hr hC rate hRate heq hRad hlog

assert_no_sorry IsKahlerRicciShrinker.measure_eq_of_radial_limit
