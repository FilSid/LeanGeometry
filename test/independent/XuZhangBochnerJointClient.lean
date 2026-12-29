import LeanGeometry.Bridges.Kahler.ShrinkerJointProjection
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Set MeasureTheory Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff
universe u
attribute [local instance] realEuclideanModel_manifold
local notation "V(" k ")" => (Fin k → ℂ)
local notation "I(" k ")" => 𝓘(ℂ, V(k))
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] [ConnectedSpace X] [T3Space X] {w : ↥(closedForms n X)}
local notation "R" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "vol(" w "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive w h)

example {f : R} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v, 0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (d : ℕ) (Φ : Flow ℝ X) (Z : X → V(d)) (G p : R), d ≤ n ∧
      IsProperMap Z ∧ Function.Surjective Z ∧
      (∀ y, IsCompact (Z ⁻¹' {y}) ∧ IsConnected (Z ⁻¹' {y})) ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (letI : MeasurableSpace X := borel X
       letI := hs.complete.sigmaCompactSpace
       ∀ s ≥ 0, ∃ (A : ↥(closedForms n X)) (hA : IsPositiveForm A),
        (∀ (e : Chart n X) z, z ∈ e.val.target →
          metricMatrix A e z = rescaledMetricMatrix w Φ a e z s) ∧
        ENNReal.ofReal (Real.exp (2 * a * (n - d : ℕ) * s)) • (vol(A,hA).map Z) =
          vol(w,hs.positive).map Z) ∧
      (∀ x, p x = G x / a) ∧
      (∀ x, G x = (a / 2) * ∑ i, ‖Z x i‖ ^ 2) ∧
      (∀ (e : Chart n X) (y : E), S y ∈ e.val.target →
        let P := fun x (b : E) ↦ T (((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ S b)
        let D := fderiv ℂ (Z ∘ e.val.symm) (S y)
        let A := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
        A ^ 2 = A ∧ A.trace = (d : ℂ) ∧
        (∀ b, A *ᵥ b = 0 ↔ D b = 0) ∧
        (∀ v, chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y v = P y v) ∧
        (∀ u v b, chartRealCovDeriv w e (fun x ↦ P x v) y u = P y (chartRealConnection w e y u v) ∧
                  chartRealCurvature w e y u v (P y b) = 0)) ∧
      ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T3Space M)
        (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : ChartedSpace V(n - d) M)
        (_ : IsManifold I(n - d) ω M) (b : ↥(closedForms (n - d) M))
        (F : C^∞⟮𝓘(ℝ, V(n - d)), M; ℝ⟯) (σ : Fin n ≃ Fin d ⊕ Fin (n - d))
        (φ : X ≃ₜ V(d) × M) (hb : IsKahlerRicciShrinker b F a),
        (∀ x, (φ x).1 = Z x) ∧
        (∀ y, φ '' (Z ⁻¹' {y}) = {y} ×ˢ (univ : Set M)) ∧
        IsHolomorphicProduct w b σ φ ∧
        (∀ (g : Chart (n - d) M) z, z ∈ g.val.target →
          ∀ v, 0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
        ∀ x, f x = (a / 2) * ∑ j, ‖(φ x).1 j‖ ^ 2 + F (φ x).2 := by
  obtain ⟨d, Φ, Z, hd, hγ, hπ, ho, -, -, -, hC, -, -, -, -,
    _, -, -, -, -, -, -, -, -, hvol, G, p, hp, hG, -, -, hgeom, M, t, h3, hc, hconn, C,
    hm, b, F, σ, φ, hb, hprod, hRic, hpot, hfst, hslice, -, -, hH, -⟩ :=
      hs.exists_aligned_joint_projection hR
  refine ⟨d, Φ, Z, G, p, hd, hπ, ho, hC, hγ, hvol.2, hp, hG, fun e y hy ↦ ?_,
    M, t, h3, hc, hconn, C, hm, b, F, σ, φ, hb, hfst, hslice, hprod, hRic, hpot⟩
  obtain ⟨hP, ht, -, -, -, -, hk, -⟩ := (hgeom e).2.1 (S y) hy
  exact ⟨hP, ht, hk, hH e y hy, (hgeom e).2.2 y hy⟩

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_aligned_joint_projection
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_joint_projection
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_aligned_joint_projection
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_joint_projection
