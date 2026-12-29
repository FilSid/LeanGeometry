module

public import LeanGeometry.Bridges.Kahler.AnticanonicalImageTranslations
public import LeanGeometry.Bridges.Kahler.ProjectionDensityOrbit
public import LeanGeometry.Bridges.Kahler.RotatedGradientDensity
public import LeanGeometry.Bridges.Kahler.ShrinkerSimplyConnected
public import LeanGeometry.Geometry.Kahler.LogVolumeOrbit
public import LeanGeometry.Geometry.Kahler.SubmersionRegularFlow
public import LeanGeometry.Bridges.Kahler.ShrinkerAnalyticFibration
public import LeanGeometry.Bridges.Kahler.ShrinkerNormalizedFamily

/-! # An equivariant holomorphic fibration with its direct image

The analytic substitute for the external structure theorem supplies
only a holomorphic family with an equivariant projection. The subsequent
direct image, volume and leaf calculations work for any such family
without using the auxiliary construction or its metric conclusions.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Filter Set Function Matrix MeasureTheory
open scoped ContDiff Manifold Topology TensorProduct

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V(" j ")" => (Fin j → ℂ)
local notation "E(" j ")" => EuclideanSpace ℂ (Fin j)
local notation "N(" Z ")" => {x // Z x = 0}
local notation "I(" j ")" => 𝓘(ℂ, V(j))

/-- Xu–Zhang, Lemmas 3.2 and 3.3 on the equivariant analytic fibration.
The direct image gives a positive density on the full regular base.
Its Chern curvature is semipositive in every complex direction, and
the rotated gradient preserves it. The normalization and reference
density in the orbit calculation are arbitrary. The very same density
is the normalized squared L² norm of the direct image frame. Its orbit
concavity is transported to every regular chart for the volume proof. -/
theorem exists_direct_image_submersion (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (d : ℕ) (Φ : Flow ℝ X) (π : X → V(d)), d ≤ n ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      IsProperMap π ∧ Surjective π ∧ ContMDiff I(n) I(d) ω π ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (π ∘ e.val.symm) z) ∧
      (∀ x, Surjective (mfderiv I(n) I(d) π x)) ∧
      (∀ y, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y})) ∧
      regularValues n d π id = univ ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
        fderiv ℂ (π ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
          (a : ℂ) * π (e.val.symm z) j) ∧
      (∀ t x, π (Φ t x) = diagonalFlow (fun _ ↦ (a : ℂ)) t (π x)) ∧
      (∃ b : ℝ, TendstoLocallyUniformly
        (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + b))
        (fun x ↦ (a / 2) * ∑ j, ‖π x j‖ ^ 2) atTop) ∧
      ∃ m : V(d) → ℝ, ContDiff ℝ ∞ m ∧ (∀ y, 0 < m y) ∧
        (letI : MeasurableSpace X := borel X
         letI := hs.complete.sigmaCompactSpace
         (hs.positive.measureOfVolume hs.positive.volume).map (euclideanModelEquiv d ∘ π) =
           (volume : Measure E(d)).withDensity
             (fun p ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm p)))) ∧
        (∀ y v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v, Complex.I • v])) ∧
        (∀ t y, m (diagonalFlow (fun _ ↦ Complex.I * (a : ℂ)) t y) = m y) ∧
        (∀ (α B : ℝ), 0 < B → ∀ y,
          let h := logDiagonalFlowDensity m (fun _ ↦ a) α B y
          ConcaveOn ℝ (Ici 0) h ∧ ((∃ l, ∀ t ≥ 0, l ≤ h t) →
            MonotoneOn h (Ici 0) ∧ ∀ t ≥ 0, 0 ≤ deriv h t)) ∧
        HasConcaveProjectionDensities hs.positive
          (hs.positive.scalarTransport Φ (a * (n - d : ℕ))) π id d ∧
        ∃ (_ : CompactSpace N(π)) (_ : ConnectedSpace N(π))
          (_ : ChartedSpace V(n - d) N(π)) (_ : IsManifold I(n - d) ω N(π))
          (b : ↥(closedForms (n - d) N(π))) (hb : IsPositiveForm b)
          (P : V(n) ≃L[ℂ] (V(d) × V(n - d))) (T : V(d) × N(π) ≃ₜ X) (C : ℝ),
          0 < C ∧ (∀ y x, π (T (y,x)) = y) ∧ (∀ x, T (0,x) = x.val) ∧
          ContMDiff (I(d).prod I(n - d)) I(n) ω T ∧
          ContMDiff I(n) (I(d).prod I(n - d)) ω T.symm ∧
          ∀ y, ∃ E : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage (fun p ↦ T (y,p))),
            (∀ (e : Chart (n - d) N(π)) p, p ∈ e.val.source →
              (E 1).val p = canonicalFrame e.val p ⊗ₜ[ℂ]
                anticanonicalFrame (directFamilyChart P T.toOpenPartialHomeomorph e) (T (y,p))) ∧
            ∀ Γ : PositiveVolume (n - d) N(π),
              letI : MeasurableSpace N(π) := borel N(π)
              let H := fun p ↦ anticanonicalNormSq hs.positive.volume Γ p (T (y,p)) ((E 1).val p)
              Integrable H (hb.measureOfVolume Γ) ∧
                m y = C * ∫ p, H p ∂hb.measureOfVolume Γ := by
  obtain ⟨d, Φ, Z, -, hγ, hZ, -, -, hh, -, -, hr, hRate, -, ht⟩ :=
    hs.exists_trivialized_homogeneous_submersion hR
  obtain ⟨A, hd, h⟩ :=
    hs.exists_direct_image_of_trivialized_submersion hR Φ hγ Z hZ hh hr hRate ht
  exact ⟨d, Φ, A ∘ Z, hd, hγ, h⟩

/-- Xu–Zhang, Lemmas 3.2 and 3.3 on the equivariant analytic fibration.
The direct image gives a positive density on the full regular base.
Its Chern curvature is semipositive in every complex direction, and
the rotated gradient preserves it. The normalization and reference
density in the orbit calculation are arbitrary. -/
theorem exists_homogeneous_submersion_with_density (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (d : ℕ) (Φ : Flow ℝ X) (π : X → V(d)), d ≤ n ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      IsProperMap π ∧ Surjective π ∧ ContMDiff I(n) I(d) ω π ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (π ∘ e.val.symm) z) ∧
      (∀ x, Surjective (mfderiv I(n) I(d) π x)) ∧
      (∀ y, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y})) ∧
      regularValues n d π id = univ ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
        fderiv ℂ (π ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
          (a : ℂ) * π (e.val.symm z) j) ∧
      (∀ t x, π (Φ t x) = diagonalFlow (fun _ ↦ (a : ℂ)) t (π x)) ∧
      (∃ b : ℝ, TendstoLocallyUniformly
        (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + b))
        (fun x ↦ (a / 2) * ∑ j, ‖π x j‖ ^ 2) atTop) ∧
      ∃ m : V(d) → ℝ, ContDiff ℝ ∞ m ∧ (∀ y, 0 < m y) ∧
        (letI : MeasurableSpace X := borel X
         letI := hs.complete.sigmaCompactSpace
         (hs.positive.measureOfVolume hs.positive.volume).map (euclideanModelEquiv d ∘ π) =
           (volume : Measure E(d)).withDensity
             (fun p ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm p)))) ∧
        (∀ y v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v, Complex.I • v])) ∧
        (∀ t y, m (diagonalFlow (fun _ ↦ Complex.I * (a : ℂ)) t y) = m y) ∧
        ∀ (α B : ℝ), 0 < B → ∀ y,
          let h := logDiagonalFlowDensity m (fun _ ↦ a) α B y
          ConcaveOn ℝ (Ici 0) h ∧ ((∃ l, ∀ t ≥ 0, l ≤ h t) →
            MonotoneOn h (Ici 0) ∧ ∀ t ≥ 0, 0 ≤ deriv h t) := by
  obtain ⟨d, Φ, π, hd, hγ, hπ, ho, hm, hh, hsub, hc, hu, hr, he, hl,
    m, hsm, hp, hmap, hcurv, hrot, hconc, -⟩ := hs.exists_direct_image_submersion hR
  exact ⟨d, Φ, π, hd, hγ, hπ, ho, hm, hh, hsub, hc, hu, hr, he, hl,
    m, hsm, hp, hmap, hcurv, hrot, hconc⟩

/-- One proper holomorphic submersion has connected compact fibers,
the full regular base, positive homogeneous weights and the rescaled
radial potential. The gradient trajectories descend to its diagonal flow. -/
theorem exists_homogeneous_submersion (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (d : ℕ) (Φ : Flow ℝ X) (π : X → V(d)), d ≤ n ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      IsProperMap π ∧ Surjective π ∧ ContMDiff I(n) I(d) ω π ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (π ∘ e.val.symm) z) ∧
      (∀ x, Surjective (mfderiv I(n) I(d) π x)) ∧
      (∀ y, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y})) ∧
      regularValues n d π id = univ ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
        fderiv ℂ (π ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
          (a : ℂ) * π (e.val.symm z) j) ∧
      (∀ t x, π (Φ t x) = diagonalFlow (fun _ ↦ (a : ℂ)) t (π x)) ∧
      ∃ b : ℝ, TendstoLocallyUniformly
        (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + b))
        (fun x ↦ (a / 2) * ∑ j, ‖π x j‖ ^ 2) atTop := by
  obtain ⟨d, Φ, π, hd, hγ, hπ, ho, hm, hh, hsub, hc, hu, hr, he, hl, -⟩ :=
    hs.exists_homogeneous_submersion_with_density hR
  exact ⟨d, Φ, π, hd, hγ, hπ, ho, hm, hh, hsub, hc, hu, hr, he, hl⟩

end LeanGeometry.Kahler.IsKahlerRicciShrinker
