import LeanGeometry.Bridges.Kahler.ShrinkerFamilyProduct
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Function Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff Manifold
attribute [local instance] realEuclideanModel_manifold

universe u
local notation "V(" j ")" => (Fin j → ℂ)
local notation "I(" j ")" => 𝓘(ℂ, V(j))
local notation "N(" Z ")" => {x // Z x = 0}
variable {n d : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (Z : X → V(d)) (hp : IsProperMap Z)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hr : regularValues n d Z id = univ)
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (a : ℂ) * Z (e.val.symm z) j)
    [CompactSpace N(Z)] [ConnectedSpace N(Z)]
    [ChartedSpace V(n - d) N(Z)] [IsManifold I(n - d) ω N(Z)]
    {b : ↥(closedForms (n - d) N(Z))} (hb : IsPositiveForm b)
    (L : V(n) ≃L[ℂ] (V(d) × V(n - d))) (T : V(d) × N(Z) ≃ₜ X)
    (hT : ∀ y x, Z (T (y,x)) = y) (h₀ : ∀ x, T (0,x) = x.val)
    (hT₁ : ContMDiff (I(d).prod I(n - d)) I(n) ω T)
    (hTi : ContMDiff I(n) (I(d).prod I(n - d)) ω T.symm) :
    ∃ (A : V(d) ≃L[ℂ] V(d)) (m : V(d) → ℝ),
      let π := A ∘ Z
      d ≤ n ∧ (∀ t x, π (Φ t x) = diagonalFlow (fun _ ↦ (a : ℂ)) t (π x)) ∧
      ContDiff ℝ ∞ m ∧ (∀ y, 0 < m y) ∧
      (∀ y v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v, Complex.I • v])) ∧
      (∀ y, m y = m 0) ∧
      (letI : MeasurableSpace X := borel X
       letI := hs.complete.sigmaCompactSpace
       let μ := hs.positive.measureOfVolume hs.positive.volume
       μ.map (euclideanModelEquiv d ∘ π) =
         ENNReal.ofReal (m 0) • (volume : Measure (EuclideanSpace ℂ (Fin d))) ∧
       ∀ s ≥ 0, ∃ (W : ↥(closedForms n X)) (hW : IsPositiveForm W),
         (∀ (e : Chart n X) z, z ∈ e.val.target →
            metricMatrix W e z = rescaledMetricMatrix w Φ a e z s) ∧
         ENNReal.ofReal (Real.exp (2 * a * (n - d : ℕ) * s)) •
           (hW.measureOfVolume hW.volume).map π = μ.map π) ∧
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
        (∀ y, φ '' (Z ⁻¹' {y}) = {A y} ×ˢ (univ : Set M)) := by
  obtain ⟨A, hdim, -, -, -, -, -, -, -, -, heq, -, m, hsm, hpos, -, hc, -, -, -, -,
    hmeas, _, _, -, -, -, -, -, M, t, h₃, hK, hconn, C, hM, B, F, σ, φ, hB, hprod, hRic,
    hpot, hφ, hslice, hconst, hflat, -⟩ :=
    hs.exists_aligned_product_of_trivialized_submersion hR Φ hγ Z hp hh hr hd
      ⟨inferInstance, inferInstance, inferInstance, inferInstance, b, hb, L, T, hT, h₀, hT₁, hTi⟩
  refine ⟨A, m, hdim, heq, hsm, hpos, hc, hconst, ⟨hflat, ?_⟩, M, t, h₃, hK, hconn,
    C, hM, B, F, σ, φ, hB, hprod, hRic, hpot, hφ, ?_⟩
  · let := hs.complete.sigmaCompactSpace
    intro s h
    obtain ⟨W, hW, hmat, hμ⟩ := hmeas.2 s h
    refine ⟨W, hW, hmat, ?_⟩
    rw [hW.measureOfVolume_volume, hs.positive.measureOfVolume_volume]
    exact hμ
  · intro y
    have h : (A ∘ Z) ⁻¹' {A y} = Z ⁻¹' {y} := Set.ext fun _ ↦ A.injective.eq_iff
    rw [← h]
    exact hslice (A y)

assert_no_sorry IsKahlerRicciShrinker.exists_aligned_product_of_trivialized_submersion
#print axioms IsKahlerRicciShrinker.exists_aligned_product_of_trivialized_submersion
