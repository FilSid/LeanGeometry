module

public import LeanGeometry.KahlerRicciFlow.NegativeClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import all LeanGeometry.Geometry.Kahler.ChartNorm

/-!
# KAWA pp. 23 and 41. Interior estimates on unit time intervals

The change of time takes the original flow to another unnormalized flow.
Its comparison constant is independent of the starting time. The midpoint
estimate used below is the positive-order interior part of Theorem 3.11 in
local coordinates, for global solutions and one fixed positive time. It is
an explicit remaining hypothesis. Order zero is proved directly.
-/

public section
namespace KAWA
open Set Filter Matrix
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {s σ : ℝ}

local notation "V" => (Fin n → ℂ)

/-- Parabolic rescaling from the interval [s,1+2s) to [0,1). -/
@[expose] noncomputable def timeSlab (w : ℝ → ↥(closedForms n X)) (s σ : ℝ) :
    ↥(closedForms n X) := (1+s)⁻¹ • w (s+(1+s)*σ)

/-- The rescaled flow solves (1.1) with a new initial metric, also at σ=0. -/
theorem IsKahlerRicciFlowOn.timeSlab_isFlow (hw : IsKahlerRicciFlowOn w₀ w ⊤) (hs : 0 ≤ s) :
    IsKahlerRicciFlow ((1+s)⁻¹ • w s) (timeSlab w s) 1 := by
  have hp := add_pos_of_pos_of_nonneg one_pos hs
  have hT : 0 < s+(1+s) := add_pos_of_nonneg_of_pos hs hp
  obtain ⟨hsmooth,_,hk,hd⟩ := hw _ hT le_top
  let g := fun r ↦ s+(1+s)*r
  have hm : MapsTo g (Ico 0 1) (Ico 0 (s+(1+s))) := by
    intro t ht
    exact ⟨add_nonneg hs (mul_nonneg hp.le ht.1),add_lt_add_right (mul_lt_of_lt_one_right hp ht.2) _⟩
  refine ⟨smooth_metric_change_time hsmooth (a := fun _ ↦ (1+s)⁻¹)
    (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ contDiffAt_const.add
      (contDiffAt_const.mul contDiffAt_id)) hm,?_,
    fun t ht ↦ (hk _ (hm ht)).smul (inv_pos.mpr hp),?_⟩
  · simp only [timeSlab,mul_zero,add_zero]
  intro t ht e z hz
  have hg : HasDerivWithinAt g (1+s) (Ico 0 1) t := by
    simpa only [mul_one] using
      (((hasDerivAt_id' t).const_mul (1+s)).const_add s).hasDerivWithinAt (s := Ico 0 1)
  have h := ((hd _ (hm ht) e z hz).scomp t hg hm).const_smul ((1+s)⁻¹)
  rw [smul_smul,inv_mul_cancel₀ hp.ne',one_smul] at h
  unfold timeSlab
  rw [ricciForm_smul (hk _ (hm ht)) (inv_pos.mpr hp)]
  exact h

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
/-- Identity on the entire time interval, with its exact scale factor. -/
theorem timeSlab_eq_normalizeFlow (w : ℝ → ↥(closedForms n X)) (hs : 0 ≤ s) (hσ : 0 ≤ σ) :
    timeSlab w s σ =
      (1+σ) • normalizeFlow w (Real.log ((1+s)*(1+σ))) := by
  have hp := add_pos_of_pos_of_nonneg one_pos hs
  have hq := add_pos_of_pos_of_nonneg one_pos hσ
  rw [timeSlab,normalizeFlow,Real.exp_neg,Real.exp_log (mul_pos hp hq),smul_smul,
    show (1+s)*(1+σ)-1 = s+(1+s)*σ by ring, _root_.mul_inv_rev,← mul_assoc,
    mul_inv_cancel₀ hq.ne',one_mul]

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
/-- Every sufficiently late normalized time is realized at a slab midpoint. -/
theorem normalizeFlow_eq_timeSlab_midpoint (w : ℝ → ↥(closedForms n X)) {t : ℝ}
    (ht : Real.log (3/2) ≤ t) :
    ∃ s : ℝ, 0 ≤ s ∧ normalizeFlow w t = (2/3 : ℝ) • timeSlab w s (1/2) := by
  let s := 2/3 * Real.exp t - 1
  have hs : 0 ≤ s := by
    have h := Real.exp_le_exp.mpr ht
    rw [Real.exp_log (by norm_num : 0 < (3/2 : ℝ))] at h
    dsimp [s]
    linarith
  refine ⟨s,hs,?_⟩
  rw [timeSlab_eq_normalizeFlow w hs (by norm_num : (0 : ℝ) ≤ 1/2),
    show (1+s)*(1+1/2) = Real.exp t by dsimp [s]; ring,
    Real.log_exp,smul_smul,show (2/3 : ℝ)*(1+1/2) = 1 by norm_num,one_smul]

/-- The same constant works for all initial times and all normalized
solutions from the chosen initial metric. -/
theorem negative_timeSlab_comparison (h₀ : IsKahler w₀)
    (hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X) :
    ∃ C : ℝ, 0 < C ∧ ∀ w, IsKahlerRicciFlowOn w₀ w ⊤ →
      ∀ s : ℝ, 0 ≤ s → ∀ σ ∈ Ico (0 : ℝ) 1, ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
        C⁻¹ * w₀.val e z ![v,Complex.I • v] ≤ (timeSlab w s σ).val e z ![v,Complex.I • v] ∧
        (timeSlab w s σ).val e z ![v,Complex.I • v] ≤ C * w₀.val e z ![v,Complex.I • v] := by
  obtain ⟨_,_,_,_,_,_,_,hall⟩ := negative_class_potentials h₀ hneg
  obtain ⟨_,C,hC,hsol⟩ := hall w₀ h₀
  refine ⟨2*C,mul_pos zero_lt_two hC,?_⟩
  intro w hw s hs σ hσ e z hz v
  have ht : 0 ≤ Real.log ((1+s)*(1+σ)) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hs) (le_add_of_nonneg_right hσ.1))
  obtain ⟨hl,hu⟩ := (hsol _ (normalize_isFlow hw)).1 _ ht e z hz v
  have hn := slab_nonneg h₀ e hz v
  have hC' : (2*C)⁻¹ ≤ C⁻¹ := inv_anti₀ hC (by linarith)
  have hp := (mul_nonneg (inv_pos.mpr hC).le hn).trans hl
  rw [timeSlab_eq_normalizeFlow w hs hσ.1]
  change _ ≤ (1+σ) * _ ∧ (1+σ) * _ ≤ _
  constructor
  · exact ((mul_le_mul_of_nonneg_right hC' hn).trans hl).trans
      (le_mul_of_one_le_left hp (le_add_of_nonneg_right hσ.1))
  rw [mul_assoc]
  exact mul_le_mul (by linarith [hσ.2]) hu hp zero_le_two

/-- Order zero needs no interior regularity estimate. The constant precedes
the flow and the time and depends only on the fixed geometric data and chart piece. -/
theorem negative_normalized_chart_zero_bound (h₀ : IsKahler w₀)
    (hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X)
    (e : Chart n X) (K : Set V) (hK : IsCompact K) (hs : K ⊆ e.val.target) :
    ∃ C : ℝ, ∀ w, IsKahlerRicciFlowOn w₀ w ⊤ → ∀ t : ℝ, 0 ≤ t →
      ∀ z ∈ K, ‖iteratedFDeriv ℝ 0 ((normalizeFlow w t).val e) z‖ ≤ C := by
  obtain ⟨_,_,_,_,_,_,_,hall⟩ := negative_class_potentials h₀ hneg
  obtain ⟨_,C,hC,hsol⟩ := hall w₀ h₀
  have hc : ContinuousOn (w₀.val e) K := fun z hz ↦
    ((w₀.property.2.1 e z (hs hz)).1.continuousAt).continuousWithinAt
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨C*M,?_⟩
  intro w hw t ht z hz
  have hn := normalize_isFlow hw
  have hp : IsKahler (normalizeFlow w t) :=
    (hn (t+1) (add_pos_of_nonneg_of_pos ht one_pos)).2.2.choose t ⟨ht,lt_add_one _⟩
  rw [norm_iteratedFDeriv_zero]
  exact (chartNorm_le_of_metric_upper hp e (hs hz) hC
    (fun v ↦ ((hsol _ hn).1 t ht e _ (hs hz) v).2)).trans
    (mul_le_mul_of_nonneg_left (hM _ hz) hC.le)

/-- For positive orders it suffices to bound the midpoint derivatives of
arbitrary unnormalized flows on [0,1) with a common comparison constant.
In particular the midpoint constant must be uniform in their initial data.
This is a conditional reduction of the higher-order step on KAWA p. 41. -/
theorem negative_normalized_chart_bound_of_midpoint (h₀ : IsKahler w₀)
    (hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X)
    (e : Chart n X) (m : ℕ) (K : Set V) (hK : IsCompact K) (hs : K ⊆ e.val.target)
    (hmid : 0 < m → ∀ D : ℝ, 0 < D → ∃ A : ℝ,
      ∀ (a : ↥(closedForms n X)) (v : ℝ → ↥(closedForms n X)),
        IsKahlerRicciFlow a v 1 →
        (∀ σ ∈ Ico (0 : ℝ) 1, ∀ (f : Chart n X) y, y ∈ f.val.target → ∀ u : V,
          D⁻¹ * w₀.val f y ![u,Complex.I • u] ≤ (v σ).val f y ![u,Complex.I • u] ∧
          (v σ).val f y ![u,Complex.I • u] ≤ D * w₀.val f y ![u,Complex.I • u]) →
        ∀ z ∈ K, ‖iteratedFDeriv ℝ m ((v (1/2)).val e) z‖ ≤ A) :
    ∃ C : ℝ, ∀ w, IsKahlerRicciFlowOn w₀ w ⊤ → ∀ t : ℝ, Real.log (3/2) ≤ t →
      ∀ z ∈ K, ‖iteratedFDeriv ℝ m ((normalizeFlow w t).val e) z‖ ≤ C := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst m
    obtain ⟨C,h⟩ := negative_normalized_chart_zero_bound h₀ hneg e K hK hs
    exact ⟨C,fun w hw t ht ↦ h w hw t ((Real.log_nonneg (by norm_num)).trans ht)⟩
  obtain ⟨D,hD,hbound⟩ := negative_timeSlab_comparison h₀ hneg
  obtain ⟨A,hA⟩ := hmid hm D hD
  refine ⟨(2/3)*A,?_⟩
  intro w hw t ht z hz
  obtain ⟨s,hs',he⟩ := normalizeFlow_eq_timeSlab_midpoint w ht
  have h := hA _ _ (hw.timeSlab_isFlow hs') (hbound w hw s hs') z hz
  rw [he]
  change ‖iteratedFDeriv ℝ m ((2/3 : ℝ) • (timeSlab w s (1/2)).val e) z‖ ≤ _
  have hp := ((timeSlab w s (1/2)).property.2.1 e z (hs hz)).1
  rw [iteratedFDeriv_const_smul_apply (hp.of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 2/3)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- Exact local bounds needed for the compactness argument in Theorem 5.2,
given only the positive-order unit-interval instance of Theorem 3.11 in
coordinates. The estimate in the hypothesis concerns arbitrary initial
metrics and arbitrary unnormalized solutions on the unit interval. -/
theorem negative_normalized_jet_bounds_of_midpoint (h₀ : IsKahler w₀)
    (hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X) (hw : IsKahlerRicciFlowOn w₀ w ⊤)
    (hmid : ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      0 < m → ∀ D : ℝ, 0 < D → ∃ A : ℝ,
      ∀ (a : ↥(closedForms n X)) (v : ℝ → ↥(closedForms n X)),
        IsKahlerRicciFlow a v 1 →
        (∀ σ ∈ Ico (0 : ℝ) 1, ∀ (f : Chart n X) y, y ∈ f.val.target → ∀ u : V,
          D⁻¹ * w₀.val f y ![u,Complex.I • u] ≤ (v σ).val f y ![u,Complex.I • u] ∧
          (v σ).val f y ![u,Complex.I • u] ≤ D * w₀.val f y ![u,Complex.I • u]) →
        ∀ z ∈ K, ‖iteratedFDeriv ℝ m ((v (1/2)).val e) z‖ ≤ A) :
    ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      ∃ C : ℝ, ∀ᶠ t in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m ((normalizeFlow w t).val e) z‖ ≤ C := by
  intro e m K hK hs
  obtain ⟨C,hC⟩ := negative_normalized_chart_bound_of_midpoint h₀ hneg e m K hK hs
    (hmid e m K hK hs)
  exact ⟨C,(eventually_ge_atTop _).mono (fun t ht ↦ hC w hw t ht)⟩

end KAWA
