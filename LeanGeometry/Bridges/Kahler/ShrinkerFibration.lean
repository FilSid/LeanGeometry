module

public import LeanGeometry.Bridges.Kahler.AnticanonicalImageTranslations
public import LeanGeometry.Bridges.Kahler.ProjectionDensityOrbit
public import LeanGeometry.Bridges.Kahler.RotatedGradientDensity
public import LeanGeometry.Bridges.Kahler.ShrinkerSimplyConnected
public import LeanGeometry.Geometry.Kahler.LogVolumeOrbit
public import LeanGeometry.Geometry.Kahler.SubmersionRegularFlow
import LeanGeometry.Bridges.Kahler.HorizontalBackwardProper
import LeanGeometry.Bridges.Kahler.ShrinkerProjectionLimit
import LeanGeometry.Bridges.Kahler.ShrinkerProper
import LeanGeometry.Bridges.Kahler.GradientFlow
import LeanGeometry.Bridges.Kahler.PrimitiveFibers
import LeanGeometry.Geometry.Kahler.HorizontalCoordinateRate
import LeanGeometry.Geometry.Kahler.ProperSubmersionFiber

/-! # An equivariant holomorphic fibration for a nonnegative Ricci shrinker

Use the whole-space limit estimate to obtain enough holomorphic functions.
The properness of the radial potential gives properness of their joint
map. The fiber argument uses proper submersions to a vector space, before
constructing a product on the shrinker. This supplies the analytic input
for the regular-base argument in the curvature range considered here.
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
  let := hs.simplyConnectedSpace hR
  obtain ⟨b, Φ, G, p, d, hd, hγ, hp, hpr, hl, -, -, hG, hP⟩ :=
    hs.exists_smooth_projection hR
  obtain ⟨-, -, s, r, Z, hZ, hh, hrot, hDs, hDr, hss, hrr, hsr, hdZ, hn, hm, hsub, -, hc⟩ :=
    hs.exists_proper_coordinates_of_limit hR Φ hγ G p hl hp hG hP
  have hz := isProperMap_of_proper_norm_sq hpr hm.continuous hn
  have ho := surjective_of_proper_holomorphic_submersion hz hm hsub
  have hq (x : X) : 2 * p x = ∑ j, ‖Z x j‖ ^ 2 := by
    rw [hp, ← mul_div_assoc, hn, mul_comm a, mul_div_cancel_right₀ _ hs.scale_pos.ne']
  have hr (e : Chart n X) z (he : z ∈ e.val.target) (j : Fin d) :
      fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (a : ℂ) * Z (e.val.symm z) j := by
    have hrange : Z (e.val.symm z) ∈ range (fderiv ℂ (Z ∘ e.val.symm) z) := by
      refine ⟨∑ i, Z (e.val.symm z) i • hs.positive.chartGradient (s i) e z, ?_⟩
      simp only [map_sum, map_smul, hdZ _ e _ he]
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    exact congrFun (hs.positive.fderiv_chartGradient_eq_smul_of_projected_gradient
      f G p Z a hh hn hq e he (hP e z he).2.2 hrange) j
  have heq := hs.positive.diagonalFlow_equivariant_of_gradient Φ hγ hm (fun _ ↦ a) hr
  refine ⟨d, Φ, Z, hd, hγ, hz, ho, hm, hh, hsub, fun y ↦
    ⟨hz.isCompact_preimage isCompact_singleton, preimage_singleton_nonempty.mpr (ho y),
      isPreconnected_fiber_of_holomorphic_submersion hz hm hsub y⟩,
    regularValues_id_eq_univ hm hsub, hr,
    heq, ⟨b, ?_⟩, ?_⟩
  · have he : (fun x ↦ (a / 2) * ∑ j, ‖Z x j‖ ^ 2) = ⇑G := by
      funext x
      linarith only [hn x]
    rwa [he]
  let := hs.complete.sigmaCompactSpace
  let : MeasurableSpace X := borel X
  let := hc
  obtain ⟨hconn, c, hN, bN, hb, P, T, hbase, hzero, hT, hTi, C, hC, hnorm, hsm, hpos, hmap⟩ :=
    hs.exists_anticanonicalImage_of_coordinates hR s r Z hZ hh hrot hDs hDr hss hrr hsr hdZ
  refine ⟨_, hsm, fun y ↦ (hpos y).1, hmap, fun y ↦ (hpos y).2, ?_⟩
  have hprf := hs.isProperMap (hs.positive.scalar_nonneg_of_ricci_nonneg hR)
  have hrotM := hs.positive.comp_euclideanRotationFlow_eq_of_map_volume f hprf
    hs.holomorphic hm (fun _ ↦ a) hr (hsm.continuous.comp (euclideanModelEquiv d).symm.continuous)
      (fun y ↦ (hpos _).1.le) hmap
  have hrotZ := fun t y ↦ hrotM t (euclideanModelEquiv d y)
  simp only [euclideanRotationFlow_apply, Function.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply] at hrotZ
  have hconc (α B : ℝ) (hB : 0 < B) (y : V(d)) := concaveOn_logDiagonalFlowDensity
    (hsm.of_le (by simp)) (fun z ↦ (hpos z).1) (a := fun _ ↦ a)
    hrotZ (fun z ↦ (hpos z).2) α hB y
  refine ⟨hrotZ, hconc, ?_, hc, hconn, c, hN, bN, hb, P, T, C, hC,
    hbase, hzero, hT, hTi, hnorm⟩
  obtain ⟨Ψ, -, hΨ, hreg⟩ := hs.exists_gradient_flow hR
  have hflow := hs.positive.gradient_flow_eq f Φ Ψ hγ hΨ
  subst Ψ
  exact hs.positive.hasConcaveProjectionDensities_of_diagonalFlow hs.equation Φ hγ hreg
    hm.continuous (fun _ ↦ a) heq (Nat.add_sub_of_le hd).symm hsm.continuous
    (fun y ↦ (hpos y).1) hmap (fun y ↦ (hconc (2 * a * d) 1 one_pos y).1)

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
