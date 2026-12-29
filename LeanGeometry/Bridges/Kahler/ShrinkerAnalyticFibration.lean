module

public import LeanGeometry.Geometry.Kahler.RicciShrinker
public import LeanGeometry.Geometry.Kahler.SubmersionRegular
import LeanGeometry.Bridges.Kahler.HorizontalBackwardProper
import LeanGeometry.Bridges.Kahler.HorizontalTranslationOrdered
import LeanGeometry.Bridges.Kahler.ShrinkerProjectionLimit
import LeanGeometry.Bridges.Kahler.ShrinkerSimplyConnected
import LeanGeometry.Geometry.Kahler.DirectFamilyTranslation
import LeanGeometry.Geometry.Kahler.HorizontalCoordinateRate
import LeanGeometry.Geometry.Kahler.ProperSubmersionFiber

/-! # An equivariant holomorphic submersion with a compact fiber

This supplies the analytic fibration used in Xu–Zhang §3 for nonnegative
Ricci curvature. The construction uses the auxiliary whole-space projection
estimate and holomorphic translations. Simple connectivity uses the auxiliary
product on the universal cover. The conclusion leaves the base metric
and the volume density undetermined.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Set Function
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V(" j ")" => (Fin j → ℂ)
local notation "N(" Z ")" => {x // Z x = 0}
local notation "I(" j ")" => 𝓘(ℂ, V(j))

/-- The gradient flow descends to scalar dilations on the entire regular
base. The trivialization is biholomorphic and restricts to the inclusion
of the zero fiber. That fiber admits a positive closed form. -/
theorem exists_trivialized_homogeneous_submersion (hs : IsKahlerRicciShrinker w f a)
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
      ∃ (_ : CompactSpace N(π)) (_ : ConnectedSpace N(π))
        (_ : ChartedSpace V(n - d) N(π)) (_ : IsManifold I(n - d) ω N(π))
        (b : ↥(closedForms (n - d) N(π))) (_hb : IsPositiveForm b)
        (_P : V(n) ≃L[ℂ] (V(d) × V(n - d))) (T : V(d) × N(π) ≃ₜ X),
        (∀ y x, π (T (y,x)) = y) ∧ (∀ x, T (0,x) = x.val) ∧
        ContMDiff (I(d).prod I(n - d)) I(n) ω T ∧
        ContMDiff I(n) (I(d).prod I(n - d)) ω T.symm := by
  let := hs.simplyConnectedSpace hR
  obtain ⟨_, Φ, G, p, d, hd, hγ, hp, hpr, hl, -, -, hG, hP⟩ :=
    hs.exists_smooth_projection hR
  obtain ⟨-, -, s, r, Z, hZ, hh, hrot, hDs, hDr, hss, hrr, hsr, hdZ, hn, hm, hsub, hzero, hc⟩ :=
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
    regularValues_id_eq_univ hm hsub, hr, heq, hc, ?_⟩
  obtain ⟨A, B, hA, hB, hAB, hBA, hZA, hZB, ha, hb, h0⟩ :=
    hs.positive.exists_ordered_translations hs.complete s r Z hZ hrot hDs hDr hss hrr hsr
  obtain ⟨c, P, hN, -, Q, hQ, b, hpos, -⟩ := exists_shrinker_zero_fiber hs hm hsub hzero
  let _ : ChartedSpace V(n - d) N(Z) := c
  let _ : IsManifold I(n - d) ω N(Z) := hN
  obtain ⟨T, ht, hbase, -, hT, hTi⟩ :=
    exists_trivialization_of_translations Z hm Q hQ A B hA hB hAB hBA hZA hZB
      (fun y e q z hz hq ↦ (ha y e q z hz hq).1)
      (fun y e q z hz hq ↦ (hb y e q z hz hq).1)
  have hconn : ConnectedSpace N(Z) := (Prod.snd_surjective.comp T.symm.surjective).connectedSpace
    (continuous_snd.comp T.symm.continuous)
  exact ⟨hconn, c, hN, b, hpos, P, T, hbase, fun x ↦ (ht 0 x).trans (h0 _), hT, hTi⟩

end LeanGeometry.Kahler.IsKahlerRicciShrinker
