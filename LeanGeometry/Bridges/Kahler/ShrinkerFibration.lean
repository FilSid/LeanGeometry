module

public import LeanGeometry.Bridges.Kahler.DirectImageTranslations
public import LeanGeometry.Bridges.Kahler.RotatedGradientDensity
public import LeanGeometry.Bridges.Kahler.ShrinkerSimplyConnected
public import LeanGeometry.Geometry.Kahler.LogVolumeOrbit
import LeanGeometry.Bridges.Kahler.ShrinkerProper
public import LeanGeometry.Geometry.Kahler.SubmersionRegularFlow
import LeanGeometry.Bridges.Kahler.HorizontalBackwardProper
import LeanGeometry.Bridges.Kahler.ShrinkerProjectionLimit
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
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V(" j ")" => (Fin j → ℂ)
local notation "E(" j ")" => EuclideanSpace ℂ (Fin j)
local notation "I(" j ")" => 𝓘(ℂ, V(j))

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
  refine ⟨d, Φ, Z, hd, hγ, hz, ho, hm, hh, hsub, fun y ↦
    ⟨hz.isCompact_preimage isCompact_singleton, preimage_singleton_nonempty.mpr (ho y),
      isPreconnected_fiber_of_holomorphic_submersion hz hm hsub y⟩,
    regularValues_id_eq_univ hm hsub, hr,
    hs.positive.diagonalFlow_equivariant_of_gradient Φ hγ hm _ hr, ⟨b, ?_⟩, ?_⟩
  · have he : (fun x ↦ (a / 2) * ∑ j, ‖Z x j‖ ^ 2) = ⇑G := by
      funext x
      linarith only [hn x]
    rwa [he]
  let := hs.complete.sigmaCompactSpace
  let : MeasurableSpace X := borel X
  let := hc
  obtain ⟨-, c, hN, bN, hb, P, T, -, -, hT, hTi, C, -, hsm, hpos, hmap⟩ :=
    hs.exists_directImage_of_coordinates hR s r Z hZ hh hrot hDs hDr hss hrr hsr hdZ
  refine ⟨_, hsm, fun y ↦ (hpos y).1, hmap, fun y ↦ (hpos y).2, ?_⟩
  have hprf := hs.isProperMap (hs.positive.scalar_nonneg_of_ricci_nonneg hR)
  have hrotM := hs.positive.comp_euclideanRotationFlow_eq_of_map_volume f hprf
    hs.holomorphic hm (fun _ ↦ a) hr (hsm.continuous.comp (euclideanModelEquiv d).symm.continuous)
      (fun y ↦ (hpos _).1.le) hmap
  have hrotZ := fun t y ↦ hrotM t (euclideanModelEquiv d y)
  simp only [euclideanRotationFlow_apply, Function.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply] at hrotZ
  exact ⟨hrotZ, fun α _ hB y ↦ concaveOn_logDiagonalFlowDensity
    (hsm.of_le (by simp)) (fun z ↦ (hpos z).1) (a := fun _ ↦ a)
    hrotZ (fun z ↦ (hpos z).2) α hB y⟩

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
