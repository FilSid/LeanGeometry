import LeanGeometry.Bridges.Kahler.ShrinkerJointProjection
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA MeasureTheory Complex Set Function Matrix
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

/- Through the joint entry point, keep the same π, Φ, m for the normalized
   logarithm, intrinsic integral, normalized projected metrics and product.
   Test the radial identity for π and φ and the horizontal kernel at every
   point, including y = 0. -/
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
      (∀ y, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y})) ∧
      (∀ t x, π (Φ t x) = diagonalFlow (fun _ ↦ (a : ℂ)) t (π x)) ∧
      ContDiff ℝ ∞ m ∧ (∀ y, 0 < m y) ∧
      M.map (euclideanModelEquiv d ∘ π) = (volume : Measure E(d)).withDensity
        (fun z ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm z))) ∧
      (∀ y v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v,I • v])) ∧
      (∀ t y, m (diagonalFlow (fun _ ↦ I * (a : ℂ)) t y) = m y) ∧
      (∀ y,
        let Ψ := diagonalFlow (fun _ : Fin d ↦ (a : ℂ))
        let W := fun t j ↦ (a : ℂ) * Ψ t y j
        let h := fun t ↦ Real.log (Real.exp (-(2 * a * d) * t) *
          (Complex.normSq (fderiv ℂ (Ψ t) y).toLinearMap.det * m (Ψ t y)) / m y)
        (∀ t, h t = Real.log (m (Ψ t y) / m y)) ∧
        (∀ t : ℝ, HasDerivAt (deriv h)
          (-2 * (-localDDC (Real.log ∘ m) (Ψ t y) ![W t,I • W t])) t) ∧
        ConcaveOn ℝ (Ici 0) h ∧ ((∃ B, ∀ t ≥ 0, B ≤ h t) →
          MonotoneOn h (Ici 0) ∧ ∀ t ≥ 0, 0 ≤ deriv h t)) ∧
      (∃ (_ : CompactSpace N(π)) (_ : ConnectedSpace N(π))
         (_ : ChartedSpace V(n-d) N(π)) (_ : IsManifold I(n-d) ω N(π))
         (b : ↥(closedForms (n-d) N(π))) (hb : IsPositiveForm b)
         (P : V(n) ≃L[ℂ] (V(d) × V(n-d))) (T : V(d) × N(π) ≃ₜ X) (K : ℝ),
       0 < K ∧ (∀ y x, π (T (y,x)) = y) ∧ (∀ x, T (0,x) = x.val) ∧
       ContMDiff (I(d).prod I(n-d)) I(n) ω T ∧ ContMDiff I(n) (I(d).prod I(n-d)) ω T.symm ∧
       ∀ y, ∃ L : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage (fun p ↦ T (y,p))),
         (∀ (e : Chart (n-d) N(π)) p, p ∈ e.val.source →
           (L 1).val p = canonicalFrame e.val p ⊗ₜ[ℂ]
             anticanonicalFrame (directFamilyChart P T.toOpenPartialHomeomorph e) (T (y,p))) ∧
         ∀ Γ : PositiveVolume (n-d) N(π), letI : MeasurableSpace N(π) := borel N(π)
           let H := fun p ↦ anticanonicalNormSq hs.positive.volume Γ p (T (y,p)) ((L 1).val p)
           Integrable H (hb.measureOfVolume Γ) ∧ m y = K * ∫ p, H p ∂hb.measureOfVolume Γ) ∧
      (let Ψ := diagonalFlow (fun _ : Fin d ↦ (a : ℂ))
       (∀ t : ℝ, M.map π = ENNReal.ofReal (Real.exp (-2 * a * d * t)) • (M.map π).map (Ψ (-t))) ∧
       ∀ t ≥ (0 : ℝ), ∃ (A : ↥(closedForms n X)) (hA : IsPositiveForm A),
           (∀ (q : Chart n X) z, z ∈ q.val.target →
             metricMatrix A q z = rescaledMetricMatrix w Φ a q z t) ∧
           ENNReal.ofReal (Real.exp (2 * a * (n-d : ℕ) * t)) •
             (riemannianVolumeMeasure (I := realEuclideanModel n) (M := X)
               (realMetricOfPositive A hA)).map π = M.map π) ∧
      ∃ (p : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯), (∀ x, 2 * p x = ∑ j, ‖π x j‖ ^ 2) ∧
        (∀ (e : Chart n X) z, z ∈ e.val.target →
          let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
          P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
          ∀ v, P *ᵥ v = 0 ↔ fderiv ℂ (π ∘ e.val.symm) z v = 0) ∧
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T3Space Y) (_ : CompactSpace Y)
        (_ : ConnectedSpace Y) (_ : ChartedSpace V(n-d) Y) (_ : IsManifold I(n-d) ω Y)
        (b : ↥(closedForms (n-d) Y)) (F : C^∞⟮𝓘(ℝ, V(n-d)), Y; ℝ⟯)
        (σ : Fin n ≃ Fin d ⊕ Fin (n-d)) (φ : X ≃ₜ V(d) × Y) (hb : IsKahlerRicciShrinker b F a),
        IsHolomorphicProduct w b σ φ ∧
        (∀ (g : Chart (n-d) Y) z, z ∈ g.val.target → ∀ v, 0 ≤ hb.positive.ricci.val g z ![v,I • v]) ∧
        (∀ x, f x = (a / 2) * ∑ j, ‖(φ x).1 j‖ ^ 2 + F (φ x).2) ∧
        (∀ x, (a / 2) * ∑ j, ‖π x j‖ ^ 2 = (a / 2) * ∑ j, ‖(φ x).1 j‖ ^ 2) ∧
        ∀ y, ∃ z, φ '' (π ⁻¹' {y}) = {z} ×ˢ (univ : Set Y) := by
  let : MeasurableSpace X := borel X
  let := hs.complete.sigmaCompactSpace
  obtain ⟨d, Φ, π, hd, hγ, hπ, ho, hhol, -, -, hf, hreg, -, heq, -,
    m, hm, hp, hmap, hcurv, hi, hc, -, hnorm, hmeasure,
    G, p, -, hG, hq, -, hP, Y, t, h3, hK, hC, C, hY, b, F, σ, φ, hb,
    hisom, hr, hpot, hslice, hrad⟩ := hs.exists_joint_projection hR
  refine ⟨d,Φ,π,m,hd,hγ,hπ,ho,hhol,hf,heq,hm,hp,?_,hcurv,hi,?_,hnorm,hmeasure,
    p,hq,?_,Y,t,h3,hK,hC,C,hY,b,F,σ,φ,hb,hisom,hr,hpot,
    fun x ↦ (hG x).symm.trans (hrad x),fun y ↦ hslice y (by rw [hreg]; exact mem_univ _)⟩
  · rw [← hs.positive.measureOfVolume_volume]
    exact hmap
  · intro y Ψ W h
    refine ⟨?_, hasDerivAt_deriv_logDiagonalFlowDensity (hm.of_le (by simp)) hp
      (a := fun _ ↦ a) hi (2*a*d) (hp y) y, hc (2*a*d) (m y) (hp y) y⟩
    intro s
    have he := congrFun (logDiagonalFlowDensity_eq hp (fun _ ↦ a) (2*a*d) (hp y) y) s
    change h s = _ at he
    rw [he,Real.log_div (hp _).ne' (hp _).ne']
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Ψ]
    ring
  intro e z hz
  obtain ⟨h₁,h₂,-,-,-,-,h₃,-⟩ := (hP e).2.1 z hz
  exact ⟨h₁,h₂,h₃⟩

assert_no_sorry IsKahlerRicciShrinker.exists_joint_projection
assert_no_sorry IsKahlerRicciShrinker.regular_geometry_of_radial_limit
assert_no_sorry IsKahlerRicciShrinker.measure_eq_of_radial_limit
#print axioms IsKahlerRicciShrinker.exists_joint_projection
#print axioms IsKahlerRicciShrinker.regular_geometry_of_radial_limit
#print axioms IsKahlerRicciShrinker.measure_eq_of_radial_limit
