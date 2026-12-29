module

public import LeanGeometry.Bridges.Kahler.DriftComparisonCoordinate
public import LeanGeometry.Geometry.Kahler.HomogeneousDifferential
import Mathlib.Tactic.Positivity

/-! # A uniform lower bound for the rescaled metric in homogeneous coordinates

The constant is uniform on a compact set of the manifold, simultaneously for
all charts, tangent vectors, nonnegative times and coordinates. Neither the
rank of the map nor the regularity of its image enters the estimate.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Set
open scoped ContDiff Manifold ComplexOrder

private theorem pi_norm_sq_le {m : ℕ} (u : Fin m → ℂ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i, ‖u i‖ ^ 2 ≤ D) : ‖u‖ ^ 2 ≤ D :=
  (Real.le_sqrt (norm_nonneg _) hD).mp <|
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦
      (Real.le_sqrt (norm_nonneg _) hD).mpr (h i)

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [SigmaCompactSpace X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

/-- On a compact set the pullback of the flat coordinate metric is bounded
by a single constant times every forward rescaled metric. -/
theorem IsKahlerRicciShrinker.homogeneous_differential_le_rescaled_on_compact
    (hs : IsKahlerRicciShrinker w f a) (Φ : Flow ℝ X)
    (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hF : ∀ t, IsCompact {x | f x ≤ t}) (hR : ∀ x, 0 ≤ hs.positive.scalar x)
    {h : X → Fin m → ℂ}
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (rate : Fin m → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (h ∘ e.val.symm) z (hs.positive.chartGradient f e z) i =
        (rate i : ℂ) * h (e.val.symm z) i)
    {K : Set X} (hK : IsCompact K) :
    ∃ C > (0 : ℝ), ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K →
      ∀ v t, 0 ≤ t → ‖fderiv ℂ (h ∘ e.val.symm) z v‖ ^ 2 ≤
        C * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re := by
  let hw := hs.positive
  let H (i : Fin m) (x : X) := h x i
  have hdiff (i : Fin m) (e : Chart n X) z (hz : z ∈ e.val.target) :
      DifferentiableAt ℂ (H i ∘ e.val.symm) z ∧
      ∀ v, fderiv ℂ (H i ∘ e.val.symm) z v = fderiv ℂ (h ∘ e.val.symm) z v i := by
    have hd := (ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp z
      ((hh e z hz).differentiableAt (by simp)).hasFDerivAt
    exact ⟨hd.differentiableAt, fun v ↦ congrArg (fun D : V →L[ℂ] ℂ ↦ D v) hd.fderiv⟩
  have hwgt (e : Chart n X) z (hz : z ∈ e.val.target) (i : Fin m) :
      fderiv ℂ (H i ∘ e.val.symm) z (hw.chartGradient f e z) =
        (rate i : ℂ) * h (e.val.symm z) i := by
    rw [(hdiff i e z hz).2, hRate e z hz]
  obtain ⟨F, b, hFb, hF₁, hfG, hsub, hgrowth⟩ :=
    hs.exists_homogeneous_coordinate_differential_bounds h hF hR hh rate hwgt
  obtain ⟨B, hB⟩ := hK.bddAbove_image F.2.continuous.continuousOn
  have hpos (x : X) : 0 ≤ f x + b := by rw [← hFb]; exact zero_le_one.trans (hF₁ x)
  have hb (x : X) : hw.gradientSq f x ≤ 2 * a * (f x + b) := by rw [← hFb]; exact hfG x
  have hM (e : Chart n X) z (hz : z ∈ e.val.target) (v : V) (t : ℝ) :
      0 ≤ (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re :=
    let hM := (hw.posDef_rescaledMetricMatrix Φ hΦ a e hz t).posSemidef
    (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)).1
  have bound (i : Fin m) : ∃ c ≥ (0 : ℝ), ∀ (e : Chart n X) z, z ∈ e.val.target →
      e.val.symm z ∈ K → ∀ v t, 0 ≤ t → ‖fderiv ℂ (H i ∘ e.val.symm) z v‖ ^ 2 ≤
        c * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re := by
    rcases lt_or_ge (rate i) a with hi | hi
    · refine ⟨0, le_rfl, fun e z hz _ v t _ ↦ ?_⟩
      have hz' : fderiv ℂ (H i ∘ e.val.symm) z v = 0 := hsub i hi e z hz v
      rw [hz', norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    obtain ⟨c, hc, hd⟩ := hgrowth i hi
    let p := rate i / a - 1
    have hp : 0 ≤ p := sub_nonneg.mpr ((one_le_div hs.scale_pos).mpr hi)
    have hB' := le_max_right B 0
    refine ⟨c * max B 0 ^ p, mul_nonneg hc (Real.rpow_nonneg hB' _), ?_⟩
    intro e z hz hx v t ht
    have hl := hw.homogeneous_differential_le Φ hγ hΦ
      (fun g y hy ↦ (hdiff i g y hy).1) hs.scale_pos hi
      (fun g y hy ↦ hwgt g y hy i) hpos hb hc
      (fun g y hy u ↦ by rw [← hFb]; exact hd g y hy u) e hz v ht
    have hle : f (e.val.symm z) + b ≤ max B 0 := by
      rw [← hFb]
      exact (hB (mem_image_of_mem F hx)).trans (le_max_left _ _)
    exact hl.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hpos _) hle hp) hc) (hM e z hz v t))
  choose c hc hbnd using bound
  let C := (∑ i, c i) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ hc i) zero_lt_one
  refine ⟨C, hC, fun e z hz hx v t ht ↦ pi_norm_sq_le _ (mul_nonneg hC.le (hM e z hz v t)) ?_⟩
  intro i
  rw [← (hdiff i e z hz).2]
  have hi : c i ≤ C := (Finset.single_le_sum (f := c) (fun j _ ↦ hc j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
  exact (hbnd i e z hz hx v t ht).trans (mul_le_mul_of_nonneg_right hi (hM e z hz v t))

end LeanGeometry.Kahler
