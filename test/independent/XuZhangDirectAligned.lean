import LeanGeometry.Bridges.Kahler.ShrinkerJointProjection
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA MeasureTheory Complex Set Function
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology TensorProduct

attribute [local instance] realEuclideanModel_manifold
universe u
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
local notation "N(" Z ")" => {x // Z x = 0}
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

/- Keep one and the same π and m through the normalized orbit, frame norm,
   actual induced fiber volumes, rescaled metric pushforwards and first
   product coordinate. No input density, projection or trivialization. -/
example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (q : Chart n X) z, z ∈ q.val.target →
      ∀ u, 0 ≤ hs.positive.ricci.val q z ![u,I • u]) :
    letI : MeasurableSpace X := borel X
    letI := hs.complete.sigmaCompactSpace
    let M := riemannianVolumeMeasure (I := realEuclideanModel n) (M := X)
      (realMetricOfPositive w hs.positive)
    ∃ (d : ℕ) (Φ : Flow ℝ X) (π : X → V(d)) (m : V(d) → ℝ),
      d ≤ n ∧ (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      IsProperMap π ∧ Surjective π ∧ ContMDiff I(n) I(d) ω π ∧
      (∀ x, Surjective (mfderiv I(n) I(d) π x)) ∧
      (∀ t x, π (Φ t x) = diagonalFlow (fun _ ↦ (a : ℂ)) t (π x)) ∧
      ContDiff ℝ ∞ m ∧ (∀ y, 0 < m y ∧ m y = m 0) ∧
      M.map (euclideanModelEquiv d ∘ π) = ENNReal.ofReal (m 0) • (volume : Measure E(d)) ∧
      (∀ y t, let Ψ := diagonalFlow (fun _ : Fin d ↦ (a : ℂ))
        Real.log (Real.exp (-(2 * a * d) * t) *
          (Complex.normSq (fderiv ℂ (Ψ t) y).toLinearMap.det * m (Ψ t y)) / m y) = 0) ∧
      (∃ (_ : CompactSpace N(π)) (_ : ConnectedSpace N(π))
         (_ : ChartedSpace V(n-d) N(π)) (_ : IsManifold I(n-d) ω N(π))
         (b : ↥(closedForms (n-d) N(π))) (hb : IsPositiveForm b)
         (T : V(d) × N(π) ≃ₜ X) (K : ℝ),
       0 < K ∧ (∀ y x, π (T (y,x)) = y) ∧
       ContMDiff (I(d).prod I(n-d)) I(n) ω T ∧ ContMDiff I(n) (I(d).prod I(n-d)) ω T.symm ∧
       ∀ y, ∃ L : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage (fun p ↦ T (y,p))),
         ∀ Γ : PositiveVolume (n-d) N(π), letI : MeasurableSpace N(π) := borel N(π)
           let H := fun p ↦ anticanonicalNormSq hs.positive.volume Γ p (T (y,p)) ((L 1).val p)
           Integrable H (hb.measureOfVolume Γ) ∧ m y = K * ∫ p, H p ∂hb.measureOfVolume Γ) ∧
      (∀ t ≥ (0 : ℝ), ∃ (A : ↥(closedForms n X)) (hA : IsPositiveForm A),
         (∀ (q : Chart n X) z, z ∈ q.val.target →
           metricMatrix A q z = rescaledMetricMatrix w Φ a q z t) ∧
         ENNReal.ofReal (Real.exp (2 * a * (n-d : ℕ) * t)) •
           (riemannianVolumeMeasure (I := realEuclideanModel n) (M := X)
             (realMetricOfPositive A hA)).map π = M.map π) ∧
      (∀ y, ∃ (U : TopologicalSpace.Opens X) (_ : Nonempty U),
        let Z := {x : U // π x.val = y}
        range (fun p : Z ↦ p.val.val) = π ⁻¹' {y} ∧
        ∃ (_ : ChartedSpace V(n-d) Z) (_ : CompactSpace Z) (_ : IsManifold I(n-d) ω Z)
          (_ : ConnectedSpace Z) (b : ↥(closedForms (n-d) Z)) (hb : IsPositiveForm b),
          (∀ (e : Chart (n-d) Z) (q : Chart n U) t, t ∈ e.val.target →
            (e.val.symm t).val ∈ q.val.source →
            let j := fun z ↦ q.val (e.val.symm z).val
            ContDiffAt ℂ ω j t ∧ Injective (fderiv ℂ j t) ∧
            ∀ v u, b.val e t ![v,u] =
              (restrictClosed w U).val q (j t) ![fderiv ℂ j t v, fderiv ℂ j t u]) ∧
          (letI : MeasurableSpace Z := borel Z
           riemannianVolumeMeasure (I := realEuclideanModel (n-d)) (M := Z)
             (realMetricOfPositive b hb) univ = ENNReal.ofReal (m y))) ∧
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T3Space Y) (_ : CompactSpace Y)
        (_ : ConnectedSpace Y) (_ : ChartedSpace V(n-d) Y) (_ : IsManifold I(n-d) ω Y)
        (b : ↥(closedForms (n-d) Y)) (F : C^∞⟮𝓘(ℝ, V(n-d)), Y; ℝ⟯)
        (σ : Fin n ≃ Fin d ⊕ Fin (n-d)) (φ : X ≃ₜ V(d) × Y) (_ : IsKahlerRicciShrinker b F a),
        IsHolomorphicProduct w b σ φ ∧ (∀ x, (φ x).1 = π x) ∧
        (∀ x, f x = (a / 2) * ∑ j, ‖π x j‖ ^ 2 + F (φ x).2) ∧
        ∀ y, φ '' (π ⁻¹' {y}) = {y} ×ˢ (univ : Set Y) := by
  let : MeasurableSpace X := borel X
  let := hs.complete.sigmaCompactSpace
  obtain ⟨d, Φ, π, hd, hγ, hπ, ho, hhol, hh, hsub, hf, hreg, hwt, heq, ⟨c,hRad⟩,
    m, hm, hp, hmap, -, -, -, hlog, hnorm, hmeasure,
    _, _, -, -, -, -, -, Y, t, h3, hK, hC, C, hY, b, F, σ, φ, hb,
    hisom, -, hpot, hφ, hslice, hk, hμ, -⟩ := hs.exists_aligned_joint_projection hR
  obtain ⟨-, -, -, hmass⟩ := hs.fiber_volume_eq_of_radial_limit hR Φ hγ hd hπ ho hh hreg
    (fun y ↦ (hf y).2.2) (fun _ ↦ a) hwt heq hRad hlog hm.continuous (fun y ↦ (hp y).le) hmap
  refine ⟨d,Φ,π,m,hd,hγ,hπ,ho,hhol,hsub,heq,hm,fun y ↦ ⟨hp y,hk y⟩,?_,?_,?_,hmeasure.2,
    ?_,Y,t,h3,hK,hC,C,hY,b,F,σ,φ,hb,hisom,hφ,?_,hslice⟩
  · rw [← hs.positive.measureOfVolume_volume]
    exact hμ
  · intro y s Ψ
    exact (congrFun (logDiagonalFlowDensity_eq hp (fun _ ↦ a) (2*a*d) (hp y) y) s).trans (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hk]
      ring)
  · obtain ⟨K,H,C,hN,bN,hbN,_,T,k,hk₀,hT,-,h₁,h₂,h₃⟩ := hnorm
    refine ⟨K,H,C,hN,bN,hbN,T,k,hk₀,hT,h₁,h₂,?_⟩
    intro y
    obtain ⟨L,-,hL⟩ := h₃ y
    exact ⟨L,hL⟩
  · intro y
    obtain ⟨U,hU,hwhole,atlas,hK,hZ,hc,g,hg,hmetric,hvol⟩ := hmass y
    refine ⟨U,hU,hwhole,atlas,hK,hZ,hc,g,hg,hmetric,?_⟩
    rw [hk, ← hg.measureOfVolume_volume]
    exact hvol
  intro x
  rw [← hφ]
  exact hpot x

assert_no_sorry IsKahlerRicciShrinker.exists_aligned_joint_projection
assert_no_sorry IsKahlerRicciShrinker.fiber_volume_eq_of_radial_limit
assert_no_sorry IsKahlerRicciShrinker.regular_geometry_with_frame_of_radial_limit
assert_no_sorry IsKahlerRicciShrinker.exists_product_of_parallel_submersion
#print axioms IsKahlerRicciShrinker.exists_aligned_joint_projection
#print axioms IsKahlerRicciShrinker.fiber_volume_eq_of_radial_limit
#print axioms IsKahlerRicciShrinker.regular_geometry_with_frame_of_radial_limit
#print axioms IsKahlerRicciShrinker.exists_product_of_parallel_submersion
