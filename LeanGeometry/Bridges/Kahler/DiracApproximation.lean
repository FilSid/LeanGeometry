module

public import LeanGeometry.Bridges.Kahler.DiracMultiplierNorm
import LeanGeometry.Bridges.Kahler.DiracDualSection
import LeanGeometry.Bridges.Kahler.DiracWeakTranspose
import LeanGeometry.Bridges.Kahler.DiracDualDensities
import LeanGeometry.Bridges.Kahler.DiracRellichNorm
import LeanGeometry.Analysis.DiracSmoothingDual
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Simultaneous approximation of localized annihilators

Use the two local densities of a functional annihilating the range,
including the commutator term contributed by the cutoff. Smooth the
distributional transpose equation, and realize the approximating densities
as globally defined sections. The two errors are controlled in the
original weighted norms.
-/

public section
namespace LeanGeometry.Kahler.PolySection

open KAWA MeasureTheory Filter Set DiracSmoothing
open scoped ContDiff Manifold InnerProductSpace

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

omit [IsManifold 𝓘(ℂ, V) ω X] [T2Space X] [CompactSpace X] in
private theorem coeff_smoothOn (t : PolySection hw f) (e : Chart n X) (I : Finset (Fin n)) :
    ContDiffOn ℝ 1 (fun z ↦ t.coeff e z I) e.val.target :=
  fun _ hz ↦ ((contDiffAt_pi.mp (t.smooth e hz) I).of_le (by simp)).contDiffWithinAt

omit [IsManifold 𝓘(ℂ, V) ω X] [T2Space X] [CompactSpace X] in
private theorem coeff_memLp (μ : Measure V) [μ.IsAddHaarMeasure] (t : PolySection hw f)
    (e : Chart n X) {K : Set V} (hK : IsCompact K) (he : K ⊆ e.val.target) (I : Finset (Fin n)) :
    MemLp (fun z ↦ t.coeff e z I) 2 (μ.restrict K) :=
  ((coeff_smoothOn t e I).continuousOn.mono he).memLp_restrict_of_subset_isCompact
    hK hK.measurableSet Subset.rfl 2

private theorem exists_coeff_bound (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (μ : Measure V) [μ.IsAddHaarMeasure] (e : Chart n X) {K : Set V}
    (hK : IsCompact K) (he : K ⊆ e.val.target) (b : ℕ) :
    ∃ C : ℝ, ∀ t : PolySection hw f,
      (∑ i : PolyIndex n b, (eLpNorm (fun z ↦ t.coeff e z i.val) 2 (μ.restrict K)).toReal) ≤
        C * ‖t‖ := by
  obtain ⟨c, hc, _, _, h⟩ := exists_norm_chart_bounds (hw := hw) (f := f) μ e hK he
  refine ⟨(Fintype.card (PolyIndex n b) : ℝ) * (Real.sqrt c)⁻¹, fun t ↦ ?_⟩
  have hi (I : Finset (Fin n)) :
      (eLpNorm (fun z ↦ t.coeff e z I) 2 (μ.restrict K)).toReal ≤ (Real.sqrt c)⁻¹ * ‖t‖ := by
    rw [← div_eq_inv_mul, le_div_iff₀' (Real.sqrt_pos.mpr hc)]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have hv := coeff_memLp μ t e hK he I
    rw [mul_pow, Real.sq_sqrt hc.le, ← Lp.norm_toLp _ hv, hv.norm_toLp_sq]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) (h t).1
    exact Finset.single_le_sum (f := fun J ↦ ∫ z in K, ‖t.coeff e z J‖ ^ 2 ∂μ)
      (fun _ _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)) (Finset.mem_univ I)
  refine (Finset.sum_le_sum (fun i _ ↦ hi i.val)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

omit [T2Space X] [CompactSpace X] in
private theorem integral_dirac (μ : Measure V) (e : Chart n X)
    (p : PolyIndex n 1 → V → ℂ) (hs : ∀ i, Function.support (p i) ⊆ e.val.target)
    (t : ↥(grade hw f 0)) :
    (∫ z, ∑ i, p i z * (gradeDirac hw f 0 t).val.coeff e z i.val ∂μ) =
      ∫ z, ∑ i, p i z * firstOrder (polyDirection n) (polyPrincipal (metricMatrix w e))
        (polyLower (chartLogWeight w f e)) (fun (j : PolyIndex n 0) y ↦
          t.val.coeff e y j.val) i z ∂μ := by
  refine integral_congr_ae (ae_of_all μ fun z ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
  by_cases hz : z ∈ e.val.target
  · rw [gradeDirac_apply, dirac_coeff _ e hz, polyDirac_eq_firstOrder _ t.property e hz]
  · rw [Function.notMem_support.mp (mt (@hs i z) hz), zero_mul, zero_mul]

/-- On each chart, approximate the localized functional and its distributional
adjoint by pairing with a single smooth odd section and its adjoint. -/
theorem exists_local_adjoint_approx (e : Chart n X) (h : FunC)
    (hs : tsupport (h : X → ℂ) ⊆ e.val.source)
    (ℓ : ↥(grade hw f 1) →L[ℂ] ℂ) (hℓ : ∀ t, ℓ (gradeDirac hw f 0 t) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ↥(grade hw f 1),
      (∀ v, ‖ℓ (gradeMultiplier hw f 1 h v) - ⟪t, v⟫_ℂ‖ ≤ ε * ‖v‖) ∧
      ∀ s, ‖ℓ (gradeMultiplier hw f 1 h (gradeDirac hw f 0 s)) -
        ⟪t, gradeDirac hw f 0 s⟫_ℂ‖ ≤ ε * ‖s‖ := by
  obtain ⟨K, u, g, hK, hKU, hu, hg, huK, hgK, heq, hwk⟩ :=
    exists_dual_densities volume e h hs ℓ hℓ
  obtain ⟨L, hL, -, hLU, happrox⟩ :=
    exists_smooth_dual_approximation hK e.val.open_target hKU (polyDirection n)
      (fun i j d ↦ (hw.polyPrincipal_smooth e i j d).of_le (by simp))
      (fun i j ↦ (hw.polyLower_smooth f e i j).continuousOn) hu hg huK hgK
      (weak_transpose_of_gradeDirac (hw := hw) (f := f) (μ := volume)
        e hK hKU hu hg huK hgK hwk)
  obtain ⟨A, hA⟩ := exists_coeff_bound hw f volume e hL hLU 1
  obtain ⟨B, hB⟩ := exists_coeff_bound hw f volume e hL hLU 0
  obtain ⟨δ, hd, hsmall⟩ := exists_pos_mul_lt hε (max A B)
  obtain ⟨p, hp, ht, hD⟩ := happrox δ hd
  obtain ⟨t, hpair⟩ := exists_section_of_dual hw f volume e hL hLU p
    (fun i ↦ (hp i).1) (fun i ↦ (hp i).2.2)
  have hbound {C r x : ℝ} (hC : C ≤ max A B) (hr : 0 ≤ r) (hx : x ≤ C * r) :
      δ * x ≤ ε * r := by
    refine (mul_le_mul_of_nonneg_left hx hd.le).trans ?_
    rw [← mul_assoc, mul_comm δ]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hC hd.le).trans hsmall.le) hr
  refine ⟨t, fun v ↦ ?_, fun s ↦ ?_⟩
  · rw [heq, show ⟪t, v⟫_ℂ = _ from hpair v.val]
    exact (ht (fun i z ↦ v.val.coeff e z i.val)
      (fun i ↦ coeff_memLp volume v.val e hL hLU i.val)).trans
      (hbound (le_max_left _ _) (norm_nonneg _) (hA v.val))
  · rw [heq, show ⟪t, gradeDirac hw f 0 s⟫_ℂ = _ from hpair (gradeDirac hw f 0 s).val,
      integral_dirac volume e u (fun i ↦ (huK i).trans hKU),
      integral_dirac volume e p (fun i ↦ (subset_tsupport _).trans ((hp i).2.2.trans hLU))]
    exact (hD (fun j z ↦ s.val.coeff e z j.val) (fun j ↦ coeff_smoothOn s.val e j.val)).trans
      (hbound (le_max_right _ _) (norm_nonneg _) (hB s.val))

end LeanGeometry.Kahler.PolySection
