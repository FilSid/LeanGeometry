import LeanGeometry.Bridges.Kahler.ShrinkerJointProjection
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Function Set MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff Manifold
attribute [local instance] realEuclideanModel_manifold

universe u
local notation "V(" j ")" => (Fin j → ℂ)
local notation "I(" j ")" => 𝓘(ℂ, V(j))
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
local notation "Vol(" b "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive b h)

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (d : ℕ) (π : X → V(d)) (Φ : Flow ℝ X) (m : V(d) → ℝ),
      d ≤ n ∧ Surjective π ∧ IsProperMap π ∧ ContMDiff I(n) I(d) ω π ∧
      (∀ x, Surjective (mfderiv I(n) I(d) π x)) ∧
      (∀ y, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y})) ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ t x, π (Φ t x) = diagonalFlow (fun _ ↦ (a : ℂ)) t (π x)) ∧
      ContDiff ℝ ∞ m ∧ (∀ y, 0 < m y) ∧
      (∀ y v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v, Complex.I • v])) ∧
      (∀ t y, m (diagonalFlow (fun _ ↦ Complex.I * (a : ℂ)) t y) = m y) ∧
      (∀ y, m y = m 0) ∧
      (letI : MeasurableSpace X := borel X
       letI := hs.complete.sigmaCompactSpace
       (hs.positive.measureOfVolume hs.positive.volume).map (euclideanModelEquiv d ∘ π) =
         ENNReal.ofReal (m 0) • (volume : Measure (EuclideanSpace ℂ (Fin d))) ∧
       ∀ s ≥ 0, ∃ (W : ↥(closedForms n X)) (hW : IsPositiveForm W),
         (∀ (e : Chart n X) z, z ∈ e.val.target →
            metricMatrix W e z = rescaledMetricMatrix w Φ a e z s) ∧
         ENNReal.ofReal (Real.exp (2 * a * (n - d : ℕ) * s)) •
           (Vol(W,hW).map π) = Vol(w,hs.positive).map π) ∧
      ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T3Space M) (_ : CompactSpace M)
        (_ : ConnectedSpace M) (_ : ChartedSpace V(n - d) M) (_ : IsManifold I(n - d) ω M)
        (B : ↥(closedForms (n - d) M)) (F : C^∞⟮𝓘(ℝ, V(n - d)), M; ℝ⟯)
        (σ : Fin n ≃ Fin d ⊕ Fin (n - d)) (φ : X ≃ₜ V(d) × M)
        (hB : IsKahlerRicciShrinker B F a),
        IsHolomorphicProduct w B σ φ ∧
        (∀ (g : Chart (n - d) M) z, z ∈ g.val.target →
          ∀ v, 0 ≤ hB.positive.ricci.val g z ![v, Complex.I • v]) ∧
        (∀ x, f x = (a / 2) * ∑ j, ‖(φ x).1 j‖ ^ 2 + F (φ x).2) ∧
        (∀ x, (φ x).1 = π x) ∧
        (∀ y, φ '' (π ⁻¹' {y}) = {y} ×ˢ (univ : Set M)) := by
  obtain ⟨d, Φ, π, hd, hγ, hπ, ho, hhol, -, hsub, hf, -, -, heq, -, m, hsm, hpos, -,
    hc, hrot, -, -, -, hmeas, _, _, -, -, -, -, -, M, t, h₃, hK, hconn, C, hM, B,
    F, σ, φ, hB, hprod, hRic, hpot, hφ, hslice, hconst, hflat, -⟩ :=
    hs.exists_aligned_joint_projection hR
  exact ⟨d, π, Φ, m, hd, ho, hπ, hhol, hsub, hf, hγ, heq, hsm, hpos, hc, hrot, hconst,
    ⟨hflat, hmeas.2⟩, M, t, h₃, hK, hconn, C, hM, B, F, σ, φ, hB, hprod, hRic, hpot,
    hφ, hslice⟩

assert_no_sorry IsKahlerRicciShrinker.exists_aligned_joint_projection
assert_no_sorry IsKahlerRicciShrinker.exists_direct_image_submersion
#print axioms IsKahlerRicciShrinker.exists_aligned_joint_projection
#print axioms IsKahlerRicciShrinker.exists_direct_image_submersion
