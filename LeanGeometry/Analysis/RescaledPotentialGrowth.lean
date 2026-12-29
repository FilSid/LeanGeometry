module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Growth at infinity of a rescaled potential

Compare a potential at the two ends of a minimizing segment, changing
the flow time as the logarithm of the radius. The comparison is uniform
in the terminal time. It transfers locally uniform convergence on a fixed
sublevel to a relative growth estimate at infinity.
-/

public section
namespace LeanGeometry

open Filter Set Real Topology

private theorem endpoint_le_of_nonneg_deriv {r R : ℝ} {f : ℝ → ℝ} (hrR : r ≤ R)
    (h : ∀ x ∈ Icc r R, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) :
    f r ≤ f R := by
  have hd : DifferentiableOn ℝ f (Icc r R) := by
    intro x hx
    obtain ⟨_, h', -⟩ := h x hx
    exact h'.differentiableAt.differentiableWithinAt
  have hm : MonotoneOn f (Icc r R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuousOn
      (hd.mono interior_subset) ?_
    intro x hx
    obtain ⟨_, h', hp⟩ := h x (interior_subset hx)
    rw [h'.deriv]
    exact hp
  exact hm (left_mem_Icc.mpr hrR) (right_mem_Icc.mpr hrR) hrR

private theorem abs_sub_le_of_deriv_bound {r R : ℝ} {V B : ℝ → ℝ} (hrR : r ≤ R)
    (h : ∀ x ∈ Icc r R, ∃ v b, HasDerivAt V v x ∧ HasDerivAt B b x ∧ |v| ≤ b) :
    |V R - V r| ≤ B R - B r := by
  have hsub : (B - V) r ≤ (B - V) R := by
    apply endpoint_le_of_nonneg_deriv hrR
    intro x hx
    obtain ⟨v, b, hv, hb, hle⟩ := h x hx
    exact ⟨_, hb.sub hv, sub_nonneg.mpr ((le_abs_self v).trans hle)⟩
  have hadd : (B + V) r ≤ (B + V) R := by
    apply endpoint_le_of_nonneg_deriv hrR
    intro x hx
    obtain ⟨v, b, hv, hb, hle⟩ := h x hx
    exact ⟨_, hb.add hv, by linarith only [(abs_le.mp hle).1]⟩
  simp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
  exact abs_le.mpr ⟨by linarith only [hadd], by linarith only [hsub]⟩

private theorem radial_young {x v d K δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hK : 0 < K) (h : v ^ 2 ≤ K / x ^ 2 * d) :
    |v| ≤ δ * d + K / (4 * δ * x ^ 2) := by
  have hs : 0 ≤ (|v| - K / (2 * δ * x ^ 2)) ^ 2 := sq_nonneg _
  rw [sub_sq, sq_abs] at hs
  have h' : 0 ≤ K / x ^ 2 * d - 2 * |v| * (K / (2 * δ * x ^ 2)) +
      (K / (2 * δ * x ^ 2)) ^ 2 := by linarith only [hs, h]
  have hmul := mul_nonneg h' (show 0 ≤ δ * x ^ 2 / K by positivity)
  apply sub_nonneg.mp
  convert hmul using 1
  field_simp
  ring

/-- Compare the normalized endpoints for any varying-time potential W.
The error only involves the initial radius, the growth constants and a
free positive parameter δ. The velocity bound is stated squared. -/
theorem rescaled_potential_segment_le {P W : ℝ → ℝ} {a r R C K δ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hrR : r ≤ R) (hK : 0 < K) (hδ : 0 < δ)
    (h₀ : |2 * P r / (a * r) - r| ≤ C) (h₁ : |2 * P R / (a * R) - R| ≤ C)
    (hd : ∀ x ∈ Icc r R, ∃ p w, HasDerivAt P p x ∧ HasDerivAt W w x ∧
      (2 * (w - 2 * W x / x) / (a * x ^ 2)) ^ 2 ≤
        K / x ^ 2 * (1 + 2 * P x / (a * x ^ 2) - 2 * p / (a * x))) :
    |2 * W R / (a * R ^ 2) - 2 * W r / (a * r ^ 2)| ≤
      2 * δ * C + K / (4 * δ * r) := by
  let V (x : ℝ) := 2 * W x / (a * x ^ 2)
  let B (x : ℝ) := δ * (x - 2 * P x / (a * x)) - K / (4 * δ * x)
  have h : |V R - V r| ≤ B R - B r := by
    apply abs_sub_le_of_deriv_bound hrR
    intro x hx
    have hx' := hr.trans_le hx.1
    obtain ⟨p, w, hp, hw, he⟩ := hd x hx
    refine ⟨_, _, ?_, ?_, radial_young hx' hδ hK he⟩
    · have hW := (hw.const_mul 2).div (((hasDerivAt_id' x).pow 2).const_mul a)
        (show a * x ^ 2 ≠ 0 by positivity)
      convert hW using 1
      simp only [Pi.pow_apply, Nat.cast_ofNat]
      field_simp
      ring
    have hP := ((hasDerivAt_id' x).sub ((hp.const_mul 2).div
      ((hasDerivAt_id' x).const_mul a) (show a * x ≠ 0 by positivity))).const_mul δ
    have hB := hP.sub ((hasDerivAt_const x K).div ((hasDerivAt_id' x).const_mul (4 * δ))
      (show 4 * δ * x ≠ 0 by positivity))
    convert hB using 1
    field_simp
    ring
  have hR : 0 < R := hr.trans_le hrR
  refine h.trans ?_
  unfold B
  have hr' := mul_le_mul_of_nonneg_left (abs_le.mp h₀).2 hδ.le
  have hR' := mul_le_mul_of_nonneg_left (abs_le.mp h₁).1 hδ.le
  linarith only [hr', hR', show 0 ≤ K / (4 * δ * R) by positivity]


private theorem radial_velocity_le {a x P p W w C : ℝ} (ha : 0 < a) (hx : 1 ≤ x)
    (hP : 0 < P) (hC : 0 < C) (hg : |2 * P / (a * x) - x| ≤ C)
    (he : (w - 2 * W / x) ^ 2 ≤ 2 * a * P * (1 + 2 * P / (a * x ^ 2) - 2 * p / (a * x))) :
    (2 * (w - 2 * W / x) / (a * x ^ 2)) ^ 2 ≤
      4 * (1 + C) / x ^ 2 * (1 + 2 * P / (a * x ^ 2) - 2 * p / (a * x)) := by
  have hx' : 0 < x := one_pos.trans_le hx
  let D := 1 + 2 * P / (a * x ^ 2) - 2 * p / (a * x)
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans he) (by positivity)
  have hb : 2 * P / (a * x ^ 2) ≤ 1 + C := by
    rw [show 2 * P / (a * x ^ 2) = (2 * P / (a * x)) / x by ring, div_le_iff₀ hx']
    linarith only [(abs_le.mp hg).2, mul_le_mul_of_nonneg_left hx hC.le]
  calc
    _ = (w - 2 * W / x) ^ 2 * (4 / (a * x ^ 2) ^ 2) := by ring
    _ ≤ 2 * a * P * D * (4 / (a * x ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = 4 * (2 * P / (a * x ^ 2)) / x ^ 2 * D := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (sq_nonneg _)) hD

private theorem radial_parameter_choice {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ δ r : ℝ, 0 < δ ∧ 1 ≤ r ∧ 2 * δ * C + 4 * (1 + C) / (4 * δ * r) ≤ ε := by
  let δ := ε / (4 * C)
  have hδ : 0 < δ := by unfold δ; positivity
  let r := max 1 (2 * (1 + C) / (δ * ε))
  have hr : 1 ≤ r := le_max_left _ _
  have hr' : 0 < r := one_pos.trans_le hr
  have hb : 2 * (1 + C) ≤ r * (δ * ε) :=
    (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  refine ⟨δ, r, hδ, hr, ?_⟩
  rw [show 2 * δ * C = ε / 2 by unfold δ; field_simp; norm_num]
  have h : 4 * (1 + C) / (4 * δ * r) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hb]
  linarith only [h]


variable {X : Type*} [TopologicalSpace X] {P G : X → ℝ} {F : ℝ → X → ℝ}

private theorem radial_limit_compare {a r R s E : ℝ} {x y : X}
    (hl : TendstoLocallyUniformly F G atTop)
    (h : ∀ T : ℝ, 0 ≤ T →
      |2 * F T x / (a * R ^ 2) - 2 * F (T + s) y / (a * r ^ 2)| ≤ E) :
    |2 * G x / (a * R ^ 2) - 2 * G y / (a * r ^ 2)| ≤ E := by
  have h' (z : X) : Tendsto (fun t ↦ F t z) atTop (𝓝 (G z)) :=
    (hl.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z)
  have hx := ((h' x).const_mul 2).div_const (a * R ^ 2)
  have hy := (((h' y).comp (tendsto_atTop_add_const_right atTop s tendsto_id)).const_mul 2).div_const
    (a * r ^ 2)
  exact le_of_tendsto (hx.sub hy).abs ((eventually_ge_atTop 0).mono fun t ht ↦ h t ht)

private theorem radial_endpoint_bound {a R C p : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hg : |2 * p / (a * R) - R| ≤ C) :
    p ≤ a * R * (R + C) / 2 := by
  have h : 2 * p / (a * R) ≤ R + C := by linarith only [(abs_le.mp hg).2]
  linarith only [(div_le_iff₀ (by positivity)).mp h]

private theorem radial_relative_bound {a R C p g ε : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hε : 0 < ε) (hC : 2 * C ≤ R)
    (hg : |2 * p / (a * R) - R| ≤ C)
    (he : |2 * g / (a * R ^ 2) - 2 * p / (a * R ^ 2)| ≤ ε / 2) :
    |g / p - 1| ≤ ε := by
  have h : R / 2 ≤ 2 * p / (a * R) := by linarith only [hC, (abs_le.mp hg).1]
  have hp : 0 < p := by
    have h' := (le_div_iff₀ (by positivity)).mp h
    linarith only [h', show 0 < R / 2 * (a * R) by positivity]
  have hb : 1 / 2 ≤ 2 * p / (a * R ^ 2) := by
    rw [show 2 * p / (a * R ^ 2) = (2 * p / (a * R)) / R by ring, le_div_iff₀ hR]
    linarith only [h]
  apply le_of_mul_le_mul_right _ (show 0 < 2 * p / (a * R ^ 2) by positivity)
  rw [← abs_of_pos (show 0 < 2 * p / (a * R ^ 2) by positivity), ← abs_mul,
    abs_of_pos (show 0 < 2 * p / (a * R ^ 2) by positivity),
    show (g / p - 1) * (2 * p / (a * R ^ 2)) =
      2 * g / (a * R ^ 2) - 2 * p / (a * R ^ 2) by field_simp]
  linarith only [he, mul_le_mul_of_nonneg_left hb hε.le]

private theorem proper_of_radial_bound (hP : ∀ x, 0 < P x)
    (hProp : ∀ A, IsCompact {x | P x ≤ A}) (hG : Continuous G)
    {A : ℝ} (h : ∀ x, A ≤ P x → |G x / P x - 1| ≤ 1 / 2) :
    IsProperMap G := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hG, fun K hK ↦ ?_⟩
  obtain ⟨B, hB⟩ := hK.bddAbove
  refine (hProp (max A (2 * B))).of_isClosed_subset (hK.isClosed.preimage hG) ?_
  intro x hx
  change P x ≤ max A (2 * B)
  by_cases hA : A ≤ P x
  · have hb : 1 / 2 ≤ G x / P x := by linarith only [(abs_le.mp (h x hA)).1]
    apply le_max_of_le_right
    linarith only [(le_div_iff₀ (hP x)).mp hb, show G x ≤ B from hB hx]
  exact le_max_of_le_left (le_of_not_ge hA)


omit [TopologicalSpace X] in
private theorem rescaled_potential_compare {a C R r δ : ℝ} {γ : ℝ → X}
    (ha : 0 < a) (hC : 0 < C) (hr : 1 ≤ r) (hrR : r ≤ R) (hδ : 0 < δ)
    (hP : ∀ x, 0 < P x) (hg : ∀ t ∈ Icc 1 R, |2 * P (γ t) / (a * t) - t| ≤ C)
    (hd : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Icc 1 R, ∃ p w,
      HasDerivAt (P ∘ γ) p t ∧ HasDerivAt (fun u ↦ F (T + log (R / u) / a) (γ u)) w t ∧
      (w - 2 * F (T + log (R / t) / a) (γ t) / t) ^ 2 ≤
        2 * a * P (γ t) * (1 + 2 * P (γ t) / (a * t ^ 2) - 2 * p / (a * t)))
    (T : ℝ) (hT : 0 ≤ T) :
    |2 * F T (γ R) / (a * R ^ 2) - 2 * F (T + log (R / r) / a) (γ r) / (a * r ^ 2)| ≤
      2 * δ * C + 4 * (1 + C) / (4 * δ * r) := by
  have hr' := one_pos.trans_le hr
  have hR := hr'.trans_le hrR
  let W := fun u ↦ F (T + log (R / u) / a) (γ u)
  have hWR : W R = F T (γ R) := by
    unfold W
    rw [div_self hR.ne', log_one, zero_div, add_zero]
  rw [← hWR]
  refine rescaled_potential_segment_le (P := P ∘ γ) (W := W) ha hr' hrR (by positivity)
    hδ (hg r ⟨hr, hrR⟩) (hg R ⟨hr.trans hrR, le_rfl⟩) ?_
  intro t ht
  have ht' : t ∈ Icc 1 R := ⟨hr.trans ht.1, ht.2⟩
  obtain ⟨p,w,hp,hw,he⟩ := hd T hT t ht'
  exact ⟨p, w, hp, hw, radial_velocity_le ha ht'.1 (hP (γ t)) hC (hg t ht') he⟩

private theorem radial_uniform_time {a r C ε : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hε : 0 < ε) (hProp : ∀ A, IsCompact {x | P x ≤ A})
    (hl : TendstoLocallyUniformly F G atTop) :
    ∃ S : ℝ, ∀ s ≥ S, ∀ y, |2 * P y / (a * r) - r| ≤ C →
      |2 * G y / (a * r ^ 2) - 2 * F s y / (a * r ^ 2)| ≤ ε := by
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (hProp (a * r * (r + C) / 2))).mp hl.tendstoLocallyUniformlyOn
  obtain ⟨S,hS⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.mp hu)
    (ε * (a * r ^ 2) / 2) (by positivity))
  refine ⟨S, fun s hs y hy ↦ ?_⟩
  have hb := hS s hs y (radial_endpoint_bound ha hr hy)
  rw [Real.dist_eq] at hb
  rw [← sub_div, ← mul_sub, abs_div, abs_of_pos (by positivity : 0 < a * r ^ 2),
    div_le_iff₀ (by positivity), abs_mul, abs_of_pos zero_lt_two]
  linarith only [hb]

private theorem radius_large_of_endpoint {a R C p L : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hC : 0 < C) (hg : |2 * p / (a * R) - R| ≤ C)
    (hp : a * L * (L + C) / 2 + 1 ≤ p) :
    L ≤ R := by
  by_contra! h
  have hm : a * R * (R + C) ≤ a * L * (L + C) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h.le ha.le) (add_le_add_left h.le C)
      (by positivity) (mul_nonneg ha.le (hR.trans h).le)
  linarith only [hm, hp, radial_endpoint_bound ha hR hg]

/-- Suppose the initial potential P has compact sublevels and sharp
quadratic growth along segments ending at all points above one fixed level.
For a locally uniform limit G of F, the derivative bound along the same
segments at logarithmically varying times implies G/P tends to one at
infinity. In particular G is proper. No extension of a segment is required. -/
theorem rescaled_potential_growth {a B C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hP : ∀ x, 0 < P x) (hProp : ∀ A, IsCompact {x | P x ≤ A}) (hG : Continuous G)
    (hl : TendstoLocallyUniformly F G atTop) (hzero : ∀ x, F 0 x = P x)
    (hseg : ∀ x, B ≤ P x → ∃ (γ : ℝ → X) (R : ℝ), γ R = x ∧ 1 ≤ R ∧
      (∀ t ∈ Icc 1 R, |2 * P (γ t) / (a * t) - t| ≤ C) ∧
      ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Icc 1 R, ∃ p w,
        HasDerivAt (P ∘ γ) p t ∧ HasDerivAt (fun u ↦ F (T + log (R / u) / a) (γ u)) w t ∧
        (w - 2 * F (T + log (R / t) / a) (γ t) / t) ^ 2 ≤
          2 * a * P (γ t) * (1 + 2 * P (γ t) / (a * t ^ 2) - 2 * p / (a * t))) :
    (∀ ε : ℝ, 0 < ε → ∃ A, ∀ x, A ≤ P x → |G x / P x - 1| ≤ ε) ∧ IsProperMap G := by
  suffices h : ∀ ε : ℝ, 0 < ε → ∃ A, ∀ x, A ≤ P x → |G x / P x - 1| ≤ ε by
    obtain ⟨_,hb⟩ := h (1 / 2) (by norm_num)
    exact ⟨h, proper_of_radial_bound hP hProp hG hb⟩
  intro ε hε
  obtain ⟨δ,r,hδ,hr,herr⟩ := radial_parameter_choice hC (show 0 < ε / 6 by positivity)
  have hr' := one_pos.trans_le hr
  obtain ⟨S,hS⟩ := radial_uniform_time (C := C) ha hr' (show 0 < ε / 6 by positivity) hProp hl
  let L := max r (max (2 * C) (exp (S * a) * r))
  refine ⟨max B (a * L * (L + C) / 2 + 1), ?_⟩
  intro x hx
  obtain ⟨γ,R,rfl,hR,hg,hd⟩ := hseg x (le_trans (le_max_left _ _) hx)
  have hR' := one_pos.trans_le hR
  have hend := hg R (right_mem_Icc.mpr hR)
  have hL : L ≤ R := radius_large_of_endpoint ha hR' hC hend (le_trans (le_max_right _ _) hx)
  obtain ⟨hrR, hCR, hSR⟩ := (max_le_iff.mp hL).imp_right max_le_iff.mp
  have hs : S ≤ log (R / r) / a := by
    rw [le_div_iff₀ ha, le_log_iff_exp_le (by positivity), le_div_iff₀ hr']
    exact hSR
  have h := rescaled_potential_compare ha hC hr hrR hδ hP hg hd
  have hlim := radial_limit_compare hl h
  have hinit := h 0 le_rfl
  rw [hzero, zero_add] at hinit
  have hmid := hS _ hs _ (hg r ⟨hr,hrR⟩)
  refine radial_relative_bound ha hR' hε hCR hend ?_
  obtain ⟨h₁,h₂⟩ := abs_le.mp hlim
  obtain ⟨h₃,h₄⟩ := abs_le.mp hmid
  obtain ⟨h₅,h₆⟩ := abs_le.mp hinit
  exact abs_le.mpr ⟨by linarith only [h₁,h₃,h₆,herr], by linarith only [h₂,h₄,h₅,herr]⟩

end LeanGeometry
