import LeanGeometry.Bridges.Kahler.ShrinkerNormalizedFamily
import LeanGeometry.Bridges.Kahler.ShrinkerAnalyticFibration
import LeanGeometry.Bridges.Kahler.GradientFlow
import LeanGeometry.Bridges.Kahler.PrimitiveFibers
import LeanGeometry.Bridges.Kahler.ShrinkerHomogeneousBound
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Function Set Filter MeasureTheory Matrix
open scoped ContDiff Manifold TensorProduct

local notation "V(" j ")" => (Fin j → ℂ)
local notation "E(" j ")" => EuclideanSpace ℂ (Fin j)
local notation "I(" j ")" => 𝓘(ℂ, V(j))
local notation "N(" Z ")" => {x // Z x = 0}
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    letI : MeasurableSpace X := borel X
    letI := hs.complete.sigmaCompactSpace
    ∃ (d : ℕ) (Z : X → V(d)) (A : V(d) ≃L[ℂ] V(d)) (Φ : Flow ℝ X) (m : V(d) → ℝ),
      let π := A ∘ Z
      let Ψ := diagonalFlow (fun _ : Fin d ↦ (a : ℂ))
      let ν := hs.positive.measureOfVolume hs.positive.volume
      let ρ := hs.positive.scalarTransport Φ (a * (n - d : ℕ))
      d ≤ n ∧ (∀ y, π ⁻¹' {A y} = Z ⁻¹' {y}) ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      Surjective π ∧ IsProperMap π ∧ ContMDiff I(n) I(d) ω π ∧
      (∀ x, Surjective (mfderiv I(n) I(d) π x)) ∧
      (∀ y, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y})) ∧
      π ⁻¹' (regularValues n d π id) = univ ∧
      ContDiff ℝ ∞ m ∧ (∀ y, 0 < m y) ∧
      ν.map (euclideanModelEquiv d ∘ π) =
        (volume : Measure E(d)).withDensity
          (fun y ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm y))) ∧
      (∀ y v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v, Complex.I • v])) ∧
      (∀ t y, m (diagonalFlow (fun _ ↦ Complex.I * (a : ℂ)) t y) = m y) ∧
      (∀ y, let h := logDiagonalFlowDensity m (fun _ ↦ a) (2 * a * d) (m y) y
        ConcaveOn ℝ (Ici 0) h ∧
        (∀ t : ℝ, let W := fun j ↦ (a : ℂ) * Ψ t y j
          HasDerivAt (deriv h) (-2 * (-localDDC (Real.log ∘ m) (Ψ t y) ![W, Complex.I • W])) t) ∧
        ((∃ l, ∀ t ≥ 0, l ≤ h t) → MonotoneOn h (Ici 0) ∧ ∀ t ≥ 0, 0 ≤ deriv h t)) ∧
      (∀ t : ℝ, (ν.withDensity (fun x ↦ ENNReal.ofReal (ρ t x))).map (euclideanModelEquiv d ∘ π) =
        (volume : Measure E(d)).withDensity (fun y ↦
          let z := (euclideanModelEquiv d).symm y
          ENNReal.ofReal (Real.exp (-2 * a * d * t) *
            (Complex.normSq (fderiv ℂ (Ψ t) z).toLinearMap.det * m (Ψ t z))))) ∧
      HasConcaveProjectionDensities hs.positive ρ π id d ∧
      (∀ K : Set V(d), IsCompact K → ∃ C > (0 : ℝ), ∀ (e : Chart n X) z, z ∈ e.val.target →
        π (e.val.symm z) ∈ K → ∀ v t, 0 ≤ t → ‖fderiv ℂ (π ∘ e.val.symm) z v‖ ^ 2 ≤
          C * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re) ∧
      (∃ c : ℝ, TendstoLocallyUniformly (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + c))
        (fun x ↦ (a / 2) * ∑ j, ‖π x j‖ ^ 2) atTop) ∧
      ∃ (_ : CompactSpace N(π)) (_ : ConnectedSpace N(π))
        (_ : ChartedSpace V(n - d) N(π)) (_ : IsManifold I(n - d) ω N(π))
        (b : ↥(closedForms (n - d) N(π))) (hb : IsPositiveForm b)
        (T : V(d) × N(π) ≃ₜ X) (C : ℝ),
        0 < C ∧ (∀ y x, π (T (y,x)) = y) ∧ (∀ x, T (0,x) = x.val) ∧
        ContMDiff (I(d).prod I(n - d)) I(n) ω T ∧
        ContMDiff I(n) (I(d).prod I(n - d)) ω T.symm ∧
        ∀ y, ∃ F : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage (fun p ↦ T (y,p))),
          letI : MeasurableSpace N(π) := borel N(π)
          let H := fun p ↦ anticanonicalNormSq hs.positive.volume hb.volume p (T (y,p)) ((F 1).val p)
          Integrable H (hb.measureOfVolume hb.volume) ∧
            m y = C * ∫ p, H p ∂hb.measureOfVolume hb.volume := by
  let : MeasurableSpace X := borel X
  let := hs.complete.sigmaCompactSpace
  obtain ⟨d, Φ, Z, -, hγ, hp, -, -, hh, -, -, hreg, hrate, -, htriv⟩ :=
    hs.exists_trivialized_homogeneous_submersion hR
  obtain ⟨A, hd, hπ, ho, hhol, hhπ, hdπ, hF, hrv, hv, heq, hlim, m, hsm, hpos, hmap,
    hcurv, hrot, hlog, hconc, hk, hconn, C, hm, b, hb, _, T, c, hc, ht, hzero, hT, hTi, hL⟩ :=
    hs.exists_direct_image_of_trivialized_submersion hR Φ hγ Z hp hh hreg hrate htriv
  refine ⟨d, Z, A, Φ, m, hd, ?_, hγ, heq, ho, hπ, hhol, hdπ, hF,
    by rw [hrv, preimage_univ], hsm, hpos, hmap, hcurv, hrot, ?_, ?_, hconc, ?_, hlim,
    hk, hconn, C, hm, b, hb, T, c, hc, ht, hzero, hT, hTi, ?_⟩
  · intro y
    ext x
    exact A.injective.eq_iff
  · intro y
    have h := hlog (2 * a * d) (m y) (hpos y) y
    exact ⟨h.1, hasDerivAt_deriv_logDiagonalFlowDensity (hsm.of_le (by simp)) hpos
      hrot (2 * a * d) (hpos y) y, h.2⟩
  · obtain ⟨Ψ, -, hΨ, hflow⟩ := hs.exists_gradient_flow hR
    have hEq := hs.positive.gradient_flow_eq f Φ Ψ hγ hΨ
    subst Ψ
    let D := diagonalFlow (fun _ : Fin d ↦ (a : ℂ))
    have hD (s : ℝ) : Differentiable ℂ (D s) :=
      differentiable_pi.mpr fun j ↦
        (differentiable_const (Complex.exp ((a : ℂ) * s))).mul (differentiable_apply j)
    exact hs.positive.map_scalarTransport_eq_holomorphicDensity hs.equation Φ hγ hflow
      hhol.continuous D hD heq (Nat.add_sub_of_le hd).symm (m := m) hmap
  · intro K hK
    exact hs.homogeneous_differential_bound hR Φ hγ hhπ (fun _ ↦ a) hv (hπ.isCompact_preimage hK)
  · intro y
    exact (hL y).imp fun _ h ↦ h.2 hb.volume

assert_no_sorry IsKahlerRicciShrinker.exists_direct_image_of_trivialized_submersion
#print axioms IsKahlerRicciShrinker.exists_direct_image_of_trivialized_submersion
#print axioms IsKahlerRicciShrinker.exists_density_of_trivialization
#print axioms IsKahlerRicciShrinker.homogeneous_differential_bound
