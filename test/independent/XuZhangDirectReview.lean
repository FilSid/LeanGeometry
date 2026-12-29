import LeanGeometry.Bridges.Kahler.DirectImageTranslations
import LeanGeometry.Geometry.Kahler.AnticanonicalImage
import LeanGeometry.Bridges.Kahler.RotatedGradientDensity
import LeanGeometry.Geometry.Kahler.LogVolumeOrbit
import Mathlib.Util.AssertNoSorry

/- Independent client for the restricted family and orbit statements. -/
open LeanGeometry.Kahler KAWA MeasureTheory Complex Set
open scoped Manifold ContDiff Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {d n r : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
  [ChartedSpace V(n) X] [ChartedSpace V(r) N]
  [IsManifold I(n) ω X] [IsManifold I(r) ω N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [T2Space X] [SigmaCompactSpace X]
  {w : ↥(closedForms n X)} {b : ↥(closedForms r N)}

example (hw : IsPositiveForm w) (hb : IsPositiveForm b)
    (hR : ∀ (q : Chart n X) z, z ∈ q.val.target → ∀ u, 0 ≤ hw.ricci.val q z ![u,I • u])
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (π : X → V(d))
    (T : V(d) × N ≃ₜ X) (hT : ContMDiff (I(d).prod I(r)) I(n) ω T)
    (hTi : ContMDiff I(n) (I(d).prod I(r)) ω T.symm)
    (hπ : ∀ y x, π (T (y,x)) = y) (hhol : ContMDiff I(n) I(d) ω π)
    (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯) (hp : IsProperMap f)
    (hQ : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (rate : Fin d → ℝ)
    (hwt : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ (π ∘ e.val.symm) z (hw.chartGradient f e z) j =
        (rate j : ℂ) * π (e.val.symm z) j) :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace N := borel N
    ∃ (m : V(d) → ℝ) (K : ℝ), 0 < K ∧ ContDiff ℝ ∞ m ∧
      (∀ y, 0 < m y ∧
        m y = K * (hb.measureOfVolume (directFiberVolume P T.toOpenPartialHomeomorph
          hT.contMDiffOn hTi.contMDiffOn hw.volume y (fun _ ↦ trivial))).real univ) ∧
      (hw.measureOfVolume hw.volume).map (euclideanModelEquiv d ∘ π) =
        (volume : Measure E(d)).withDensity
          (fun z ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm z))) ∧
      (∀ y v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v,I • v])) ∧
      (∀ t y, m (diagonalFlow (fun j ↦ I * (rate j : ℂ)) t y) = m y) ∧
      ∀ y c (Ω : ℝ), 0 < Ω →
        let Ψ := diagonalFlow (fun j ↦ (rate j : ℂ))
        let W := fun t j ↦ (rate j : ℂ) * Ψ t y j
        let h := fun t ↦ Real.log (Real.exp (-c * t) *
          (Complex.normSq (fderiv ℂ (Ψ t) y).toLinearMap.det * m (Ψ t y)) / Ω)
        (∀ t : ℝ, HasDerivAt (deriv h)
          (-2 * (-localDDC (Real.log ∘ m) (Ψ t y) ![W t,I • W t])) t) ∧
        ConcaveOn ℝ (Ici 0) h ∧ ((∃ B, ∀ t ≥ 0, B ≤ h t) →
          MonotoneOn h (Ici 0) ∧ ∀ t ≥ 0, 0 ≤ deriv h t) := by
  let : MeasurableSpace X := borel X
  let : MeasurableSpace N := borel N
  obtain ⟨K,hK,hD⟩ := exists_directImage_of_compact_trivialization hw hb P T hT hTi π hπ
  let m := fun y ↦ K * (hb.measureOfVolume (directFiberVolume P T.toOpenPartialHomeomorph
    hT.contMDiffOn hTi.contMDiffOn hw.volume y (fun _ ↦ trivial))).real univ
  obtain ⟨hm,hpt,hmap⟩ := hD hw.volume hR
  have hrot := hw.comp_euclideanRotationFlow_eq_of_map_volume f hp hQ hhol rate hwt
    (m := m ∘ (euclideanModelEquiv d).symm)
    (hm.continuous.comp (euclideanModelEquiv d).symm.continuous)
    (fun y ↦ (hpt _).1.le) hmap
  have hi (t : ℝ) (y : V(d)) :
      m (diagonalFlow (fun j ↦ I * (rate j : ℂ)) t y) = m y := by
    simpa only [Function.comp_apply,euclideanRotationFlow_apply,
      ContinuousLinearEquiv.symm_apply_apply] using hrot t (euclideanModelEquiv d y)
  have h2 : ContDiff ℝ 2 m := hm.of_le (by simp)
  have hpos : ∀ y, 0 < m y := fun y ↦ (hpt y).1
  have hcurv : ∀ y v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v,I • v]) := fun y ↦ (hpt y).2
  refine ⟨m,K,hK,hm,fun y ↦ ⟨hpos y,rfl⟩,hmap,hcurv,hi,?_⟩
  intro y c Ω hΩ Ψ W h
  exact ⟨hasDerivAt_deriv_logDiagonalFlowDensity h2 hpos hi c hΩ y,
    concaveOn_logDiagonalFlowDensity h2 hpos hi hcurv c hΩ y⟩

assert_no_sorry exists_anticanonicalImage_equiv
assert_no_sorry exists_directImage_of_trivialization
assert_no_sorry IsKahlerRicciShrinker.exists_directImage_of_coordinates
assert_no_sorry IsPositiveForm.comp_euclideanRotationFlow_eq_of_map_volume
assert_no_sorry hasDerivAt_deriv_logDiagonalFlowDensity
assert_no_sorry concaveOn_logDiagonalFlowDensity
#print axioms exists_anticanonicalImage_equiv
#print axioms exists_directImage_of_trivialization
#print axioms IsKahlerRicciShrinker.exists_directImage_of_coordinates
#print axioms IsPositiveForm.comp_euclideanRotationFlow_eq_of_map_volume
#print axioms hasDerivAt_deriv_logDiagonalFlowDensity
#print axioms concaveOn_logDiagonalFlowDensity
