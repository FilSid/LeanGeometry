module

public import LeanGeometry.Bridges.Kahler.ShrinkerFamilyDensity
public import LeanGeometry.Geometry.Kahler.SubmersionRegular
import LeanGeometry.Bridges.Kahler.ShrinkerNormalizedLimit
import LeanGeometry.Bridges.Kahler.SmoothLimitDescent
import LeanGeometry.Bridges.Kahler.PrimitiveFibers
import LeanGeometry.Geometry.Kahler.ProperSubmersionFiber
import LeanGeometry.Geometry.Kahler.SubmersionNormalization
import LeanGeometry.Geometry.Kahler.SubmersionTrivializationChange

/-! # Normalization and direct image on a given equivariant family

Choose the affine labels using the differential at one point. This
linear change of labels precedes the direct image. The orbit concavity
of its L² density goes into the regular volume argument. The smooth
limit and Euclidean horizontal leaves then determine the radial formula
for these same labels. No prior metric splitting, parallel gradients or
radial limit are used.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set Function Matrix MeasureTheory IsManifold
open scoped ContDiff Manifold Topology TensorProduct

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V(" j ")" => (Fin j → ℂ)
local notation "E(" j ")" => EuclideanSpace ℂ (Fin j)
local notation "N(" Z ")" => {x // Z x = 0}
local notation "I(" j ")" => 𝓘(ℂ, V(j))

/-- In a holomorphically trivialized family, the anticanonical norm,
the semipositive curvature, the orbit estimates and the quadratic
limit have common witnesses. The base change is complex linear and
does not alter the fibers. -/
theorem IsKahlerRicciShrinker.exists_direct_image_of_trivialized_submersion
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {d : ℕ} (Z : X → V(d)) (hZ : IsProperMap Z)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hr : regularValues n d Z id = univ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (a : ℂ) * Z (e.val.symm z) j)
    (ht :
      ∃ (_ : CompactSpace N(Z)) (_ : ConnectedSpace N(Z))
        (_ : ChartedSpace V(n - d) N(Z)) (_ : IsManifold I(n - d) ω N(Z))
        (b : ↥(closedForms (n - d) N(Z))) (_hb : IsPositiveForm b)
        (_P : V(n) ≃L[ℂ] (V(d) × V(n - d))) (T : V(d) × N(Z) ≃ₜ X),
        (∀ y x, Z (T (y,x)) = y) ∧ (∀ x, T (0,x) = x.val) ∧
        ContMDiff (I(d).prod I(n - d)) I(n) ω T ∧
        ContMDiff I(n) (I(d).prod I(n - d)) ω T.symm) :
    ∃ A : V(d) ≃L[ℂ] V(d), let π := A ∘ Z
      d ≤ n ∧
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
  have hsZ (e : Chart n X) z (hz : z ∈ e.val.target) :
      Surjective (fderiv ℂ (Z ∘ e.val.symm) z) := by
    have hreg : Z (e.val.symm z) ∈ regularValues n d Z id := by rw [hr]; exact mem_univ _
    exact hreg.2 (OpenPartialHomeomorph.refl V(d))
      ⟨mem_univ _, contDiffAt_id, id, contDiffAt_id, EventuallyEq.rfl⟩ e z hz rfl
  let x := Classical.arbitrary X
  let e₀ := achart V(n) x
  have he : x ∈ e₀.val.source := mem_chart_source _ _
  have hz := e₀.val.map_source he
  obtain ⟨A, hnorm⟩ := hs.positive.exists_normalized_submersion Z e₀ hz
    (hh e₀ _ hz) (hsZ e₀ _ hz)
  let π := A ∘ Z
  have hd : d ≤ n := by
    let D := fderiv ℂ (Z ∘ e₀.val.symm) (e₀.val x)
    have h := LinearMap.finrank_le_finrank_of_surjective (f := D.toLinearMap) (hsZ e₀ _ hz)
    simpa only [Module.finrank_pi, Fintype.card_fin] using h
  have hπ : IsProperMap π := A.toHomeomorph.isProperMap.comp hZ
  have hhπ (e : Chart n X) z (h : z ∈ e.val.target) :
      ContDiffAt ℂ ω (π ∘ e.val.symm) z :=
    A.contDiff.contDiffAt.comp z (hh e z h)
  have hm := contMDiff_of_contDiffAt_comp_chart_symm hhπ
  have hsub (y : X) : Surjective (mfderiv I(n) I(d) π y) := by
    rw [((hm y).mdifferentiableAt (by simp)).mfderiv_abuse,
      ModelWithCorners.range_eq_univ, fderivWithin_univ]
    let e := achart V(n) y
    change Surjective (fderiv ℂ (A ∘ (Z ∘ e.val.symm)) (e.val y))
    rw [ContinuousLinearEquiv.comp_fderiv]
    exact A.surjective.comp (hsZ e _ (e.val.map_source (mem_chart_source _ _)))
  have ho := surjective_of_proper_holomorphic_submersion hπ hm hsub
  have hc := isPreconnected_fiber_of_holomorphic_submersion hπ hm hsub
  have hv := regularValues_id_eq_univ hm hsub
  have ha (e : Chart n X) z (h : z ∈ e.val.target) (j : Fin d) :
      fderiv ℂ (π ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (a : ℂ) * π (e.val.symm z) j := by
    have hd' : fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient f e z) =
        (a : ℂ) • Z (e.val.symm z) := funext (hRate e z h)
    change fderiv ℂ (A ∘ (Z ∘ e.val.symm)) z _ j = _
    rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearMap.comp_apply, hd']
    exact congrFun (A.map_smul (a : ℂ) (Z (e.val.symm z))) j
  have heq := hs.positive.diagonalFlow_equivariant_of_gradient Φ hγ hm (fun _ ↦ a) ha
  obtain ⟨hk, hconn, C, hN, b, hb, P, T, hbase, hzero, hT, hTi⟩ :=
    exists_trivialization_of_linear_equiv (r := n - d) Z A ht
  obtain ⟨m, hsm, hpos, hmap, hcurv, hrot, hconc, hlog, c, hC, hL⟩ :=
    hs.exists_density_of_trivialization hR Φ hγ hm (fun _ ↦ a) ha hb P T hbase hT hTi
  obtain ⟨-, hRad⟩ := hs.exists_radial_limit_of_normalized_submersion hR Φ hγ hd
    hπ ho hhπ hv hc (fun _ ↦ a) ha ⟨e₀, _, hz, hnorm⟩ hlog
  exact ⟨A, hd, hπ, ho, hm, hhπ, hsub, fun y ↦
    ⟨hπ.isCompact_preimage isCompact_singleton, preimage_singleton_nonempty.mpr (ho y), hc y⟩,
    hv, ha, heq, hRad, m, hsm, hpos, hmap, hcurv, hrot, hconc, hlog, hk, hconn,
    C, hN, b, hb, P, T, c, hC, hbase, hzero, hT, hTi, hL⟩

end LeanGeometry.Kahler
