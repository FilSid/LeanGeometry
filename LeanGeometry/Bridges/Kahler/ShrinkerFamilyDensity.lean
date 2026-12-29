module

public import LeanGeometry.Bridges.Kahler.AnticanonicalImageMass
public import LeanGeometry.Bridges.Kahler.DirectImageTranslations
public import LeanGeometry.Bridges.Kahler.ProjectionDensityOrbit
public import LeanGeometry.Bridges.Kahler.RotatedGradientDensity
public import LeanGeometry.Geometry.Kahler.LogVolumeOrbit
import LeanGeometry.Bridges.Kahler.ShrinkerProper
import LeanGeometry.Bridges.Kahler.GradientFlow
import LeanGeometry.Bridges.Kahler.PrimitiveFibers

/-! # The direct image of a holomorphic family over affine space

Apply the anticanonical rank-one calculation to the given family and
the actual soliton metric. It suffices that the trivialization and its
inverse are holomorphic. Neither the projection nor its trivialization
has any metric normalization. The rates in the equivariance condition
are arbitrary real numbers.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set Function Matrix MeasureTheory
open scoped ContDiff Manifold Topology TensorProduct

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V(" j ")" => (Fin j → ℂ)
local notation "E(" j ")" => EuclideanSpace ℂ (Fin j)
local notation "I(" j ")" => 𝓘(ℂ, V(j))

/-- Xu–Zhang Lemmas 3.2 and 3.3 in an arbitrary trivialized family.
The frame norm, pushforward, curvature, rotation and normalized orbit
law all use one density and the original projection. -/
theorem IsKahlerRicciShrinker.exists_density_of_trivialization
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {π : X → V(d)} (hm : ContMDiff I(n) I(d) ω π) (rate : Fin d → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ (π ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * π (e.val.symm z) j)
    {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace V(r) N] [IsManifold I(r) ω N] {b : ↥(closedForms r N)}
    (hb : IsPositiveForm b) (P : V(n) ≃L[ℂ] (V(d) × V(r))) (T : V(d) × N ≃ₜ X)
    (hbase : ∀ y x, π (T (y,x)) = y)
    (hT : ContMDiff (I(d).prod I(r)) I(n) ω T)
    (hTi : ContMDiff I(n) (I(d).prod I(r)) ω T.symm) :
      ∃ m : V(d) → ℝ, ContDiff ℝ ∞ m ∧ (∀ y, 0 < m y) ∧
        (letI : MeasurableSpace X := borel X
         letI := hs.complete.sigmaCompactSpace
         (hs.positive.measureOfVolume hs.positive.volume).map (euclideanModelEquiv d ∘ π) =
           (volume : Measure E(d)).withDensity
             (fun p ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm p)))) ∧
        (∀ y v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v, Complex.I • v])) ∧
        (∀ t y, m (diagonalFlow (fun j ↦ Complex.I * (rate j : ℂ)) t y) = m y) ∧
        (∀ (α B : ℝ), 0 < B → ∀ y,
          let h := logDiagonalFlowDensity m rate α B y
          ConcaveOn ℝ (Ici 0) h ∧ ((∃ l, ∀ t ≥ 0, l ≤ h t) →
            MonotoneOn h (Ici 0) ∧ ∀ t ≥ 0, 0 ≤ deriv h t)) ∧
        HasConcaveProjectionDensities hs.positive
          (hs.positive.scalarTransport Φ (a * r)) π id d ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ y, ∃ E : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage (fun p ↦ T (y,p))),
            (∀ (e : Chart r N) p, p ∈ e.val.source →
              (E 1).val p = canonicalFrame e.val p ⊗ₜ[ℂ]
                anticanonicalFrame (directFamilyChart P T.toOpenPartialHomeomorph e) (T (y,p))) ∧
            ∀ Γ : PositiveVolume r N,
              letI : MeasurableSpace N := borel N
              let H := fun p ↦ anticanonicalNormSq hs.positive.volume Γ p (T (y,p)) ((E 1).val p)
              Integrable H (hb.measureOfVolume Γ) ∧
                m y = C * ∫ p, H p ∂hb.measureOfVolume Γ := by
  let := hs.complete.sigmaCompactSpace
  let : MeasurableSpace X := borel X
  let : MeasurableSpace N := borel N
  have hn : n = d + r := by
    simpa only [Module.finrank_pi, Fintype.card_fin, Module.finrank_prod] using
      P.toLinearEquiv.finrank_eq
  have heq := hs.positive.diagonalFlow_equivariant_of_gradient Φ hγ hm (fun j ↦ rate j) hRate
  obtain ⟨C, hC, h⟩ :=
    exists_directImage_of_compact_trivialization hs.positive hb P T hT hTi π hbase
  let m := fun y ↦ C * (hb.measureOfVolume (directFiberVolume P T.toOpenPartialHomeomorph
    hT.contMDiffOn hTi.contMDiffOn hs.positive.volume y (fun _ ↦ trivial))).real univ
  obtain ⟨hsm, hpos, hmap⟩ := h hs.positive.volume hR
  have hnorm : ∀ y, ∃ E : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage (fun p ↦ T (y,p))),
    (∀ (e : Chart r N) p, p ∈ e.val.source →
      (E 1).val p = canonicalFrame e.val p ⊗ₜ[ℂ]
        anticanonicalFrame (directFamilyChart P T.toOpenPartialHomeomorph e) (T (y,p))) ∧
    ∀ Γ : PositiveVolume r N,
      let H := fun p ↦ anticanonicalNormSq hs.positive.volume Γ p (T (y,p)) ((E 1).val p)
      Integrable H (hb.measureOfVolume Γ) ∧
        m y = C * ∫ p, H p ∂hb.measureOfVolume Γ := by
    intro y
    obtain ⟨E, he, hi⟩ := exists_anticanonicalImage_integral_of_trivialization hb P
      T.toOpenPartialHomeomorph hT.contMDiffOn hTi.contMDiffOn y (fun _ ↦ trivial)
    refine ⟨E, ?_, fun Γ ↦ ?_⟩
    · intro e p hp
      exact (he 1 e p hp).trans (one_smul ℂ _)
    · obtain ⟨_, hInt, hEq⟩ := hi 1 hs.positive.volume Γ
      rw [map_one Complex.normSq, one_mul] at hEq
      exact ⟨hInt, congrArg (C * ·) hEq.symm⟩
  have hprf := hs.isProperMap (hs.positive.scalar_nonneg_of_ricci_nonneg hR)
  have hrotM := hs.positive.comp_euclideanRotationFlow_eq_of_map_volume f hprf
    hs.holomorphic hm rate hRate (hsm.continuous.comp (euclideanModelEquiv d).symm.continuous)
      (fun y ↦ (hpos _).1.le) hmap
  have hrotZ := fun t y ↦ hrotM t (euclideanModelEquiv d y)
  simp only [euclideanRotationFlow_apply, Function.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply] at hrotZ
  have hconc (α B : ℝ) (hB : 0 < B) (y : V(d)) := concaveOn_logDiagonalFlowDensity
    (hsm.of_le (by simp)) (fun z ↦ (hpos z).1) (a := rate)
    hrotZ (fun z ↦ (hpos z).2) α hB y
  refine ⟨m, hsm, fun y ↦ (hpos y).1, hmap, fun y ↦ (hpos y).2, hrotZ, hconc, ?_, C, hC, hnorm⟩
  obtain ⟨Ψ, -, hΨ, hreg⟩ := hs.exists_gradient_flow hR
  have hflow := hs.positive.gradient_flow_eq f Φ Ψ hγ hΨ
  subst Ψ
  exact hs.positive.hasConcaveProjectionDensities_of_diagonalFlow hs.equation Φ hγ hreg
    hm.continuous rate heq hn hsm.continuous
    (fun y ↦ (hpos y).1) hmap (fun y ↦ (hconc (2 * a * d) 1 one_pos y).1)

end LeanGeometry.Kahler
