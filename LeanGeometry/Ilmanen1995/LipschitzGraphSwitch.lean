module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Switching the vertical direction of a Lipschitz graph -/

namespace LeanGeometry.Ilmanen1995

open Set Function
open scoped NNReal

/-- Coordinates whose second coordinate increases by one on displacement
by the prescribed vector `(a,b)`. -/
@[expose] public noncomputable def graphSwitchCoordinates (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (b * p.1 - a * p.2, (a * p.1 + b * p.2) / (a^2+b^2))

/-- The nondegenerate change of coordinates for a new vertical vector. -/
@[expose] public noncomputable def graphSwitchHomeomorph (a b : ℝ) (h : 0 < a^2+b^2) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := graphSwitchCoordinates a b
  invFun p := (b * p.1 / (a^2+b^2) + a * p.2, -(a * p.1 / (a^2+b^2)) + b * p.2)
  left_inv := by
    intro p
    apply Prod.ext <;> dsimp [graphSwitchCoordinates] <;> field_simp [h.ne'] <;> ring
  right_inv := by
    intro p
    apply Prod.ext <;> dsimp [graphSwitchCoordinates] <;> field_simp [h.ne'] <;> ring
  continuous_toFun :=
    ((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)).prodMk
      (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).div_const _)
  continuous_invFun :=
    (((continuous_const.mul continuous_fst).div_const _).add (continuous_const.mul continuous_snd)).prodMk
      ((((continuous_const.mul continuous_fst).div_const _).neg).add (continuous_const.mul continuous_snd))

/-- Displacing by the new vertical vector preserves the new horizontal
coordinate and increases the new vertical coordinate by the parameter. -/
public theorem graphSwitchCoordinates_line (a b : ℝ) (h : 0 < a^2+b^2) (p : ℝ × ℝ) (t : ℝ) :
    graphSwitchCoordinates a b (p.1 + a*t,p.2 + b*t) =
      ((graphSwitchCoordinates a b p).1,(graphSwitchCoordinates a b p).2+t) := by
  apply Prod.ext <;> dsimp [graphSwitchCoordinates]
  · ring
  · field_simp [h.ne']
    ring

private theorem graphSwitch_exists_local_interval {J : Set ℝ} (hJ : IsOpen J) {x : ℝ}
    (hx : x ∈ J) : ∃ l u, l < x ∧ x < u ∧ Icc l u ⊆ J := by
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hJ x hx
  refine ⟨x-r/2,x+r/2,by linarith,by linarith,?_⟩
  intro z hz
  apply hB
  change dist z x < r
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith [hz.1],by linarith [hz.2]⟩

private theorem graphSwitch_positive_displacement {φ : ℝ → ℝ} {J : Set ℝ} {a b η x t : ℝ}
    (hMargin : ∀ ⦃x y⦄, x ∈ J → y ∈ J → x < y →
      η*(y-x) ≤ b*(y-x)-a*(φ y-φ x))
    (hVertical : a = 0 → η ≤ b) (hx : x ∈ J) (hxt : x+a*t ∈ J) (ht : 0 < t) :
    η*t ≤ φ x+b*t-φ (x+a*t) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hn : 0 < -a := neg_pos.mpr ha
    have hStep := hMargin hxt hx (add_lt_of_neg_right _ (mul_neg_of_neg_of_pos ha ht))
    apply (mul_le_mul_iff_right₀ hn).mp
    convert hStep using 1 <;> ring
  · have hb := mul_le_mul_of_nonneg_right (hVertical ha) ht.le
    simpa [ha] using hb
  · have hStep := hMargin hx hxt (lt_add_of_pos_right _ (mul_pos ha ht))
    apply (mul_le_mul_iff_right₀ ha).mp
    convert hStep using 1 <;> ring

private theorem graphSwitch_displacement_side {φ : ℝ → ℝ} {J : Set ℝ} {a b η x t : ℝ}
    (hη : 0 < η)
    (hMargin : ∀ ⦃x y⦄, x ∈ J → y ∈ J → x < y →
      η*(y-x) ≤ b*(y-x)-a*(φ y-φ x))
    (hVertical : a = 0 → η ≤ b) (hx : x ∈ J) (hxt : x+a*t ∈ J) :
    (φ (x+a*t) < φ x+b*t ↔ 0 < t) ∧ (φ (x+a*t) ≤ φ x+b*t ↔ 0 ≤ t) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hNeg := graphSwitch_positive_displacement hMargin hVertical hxt
      (show (x+a*t)+a*(-t) ∈ J by
        rw [show (x+a*t)+a*(-t)=x by ring]; exact hx) (neg_pos.mpr ht)
    rw [show (x+a*t)+a*(-t)=x by ring] at hNeg
    have hLt : φ x+b*t < φ (x+a*t) := by linarith [mul_pos hη (neg_pos.mpr ht)]
    exact ⟨iff_of_false hLt.not_gt ht.not_gt,iff_of_false hLt.not_ge ht.not_ge⟩
  · simp
  · have hPos := graphSwitch_positive_displacement hMargin hVertical hx hxt ht
    have hLt : φ (x+a*t) < φ x+b*t := by linarith [mul_pos hη ht]
    exact ⟨iff_of_true hLt ht,iff_of_true hLt.le ht.le⟩

/-- Uniform positive projected secant slope permits exact regraphing over
the locally open transformed horizontal interval. The inverse horizontal
coordinate has Lipschitz constant `η⁻¹`, and the transformed graph has
the displayed quantitative Lipschitz constant. Both epigraph sides are
read on the common domain of the old and new graph descriptions. -/
public theorem exists_regraph_of_uniform_transverse_slope
    (φ : ℝ → ℝ) {L : ℝ≥0} {J : Set ℝ} (hJ : IsOpen J) (hNonempty : J.Nonempty)
    (hφ : LipschitzOnWith L φ J) {a b η : ℝ} (hη : 0 < η)
    (hMargin : ∀ ⦃x y⦄, x ∈ J → y ∈ J → x < y →
      η*(y-x) ≤ b*(y-x)-a*(φ y-φ x)) :
    let τ (x : ℝ) := b*x - a*φ x
    let K := τ '' J
    0 < a^2+b^2 ∧ IsOpen K ∧
    ∃ θ ψ : ℝ → ℝ,
      LipschitzOnWith (Real.toNNReal η⁻¹) θ K ∧
      LipschitzOnWith (Real.toNNReal (((|a| + |b| * (L : ℝ))/(a^2+b^2))*η⁻¹)) ψ K ∧
      (∀ u ∈ K, θ u ∈ J ∧ τ (θ u) = u) ∧
      (∀ x ∈ J, θ (τ x) = x ∧ ψ (τ x) = (a*x+b*φ x)/(a^2+b^2)) ∧
      ∀ p : ℝ × ℝ, p.1 ∈ J → (graphSwitchCoordinates a b p).1 ∈ K →
        (φ p.1 < p.2 ↔ ψ (graphSwitchCoordinates a b p).1 < (graphSwitchCoordinates a b p).2) ∧
        (φ p.1 ≤ p.2 ↔ ψ (graphSwitchCoordinates a b p).1 ≤ (graphSwitchCoordinates a b p).2) := by
  classical
  intro τ K
  have hVertical (ha : a = 0) : η ≤ b := by
    obtain ⟨x,hx⟩ := hNonempty
    obtain ⟨l,u,hl,hu,hLU⟩ := graphSwitch_exists_local_interval hJ hx
    have hStep := hMargin hx (hLU ⟨(hl.trans hu).le,le_rfl⟩) hu
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr hu)).mp
    simpa [ha] using hStep
  have hNorm : 0 < a^2+b^2 := by
    by_cases ha : a = 0
    · have hb := hη.trans_le (hVertical ha)
      rw [ha,zero_pow (by decide : 2 ≠ 0),zero_add]
      exact sq_pos_of_pos hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
  have hτC : ContinuousOn τ J :=
    ((continuous_const.mul continuous_id).continuousOn).sub (continuousOn_const.mul hφ.continuousOn)
  have hτStrict : StrictMonoOn τ J := by
    intro x hx y hy hxy
    have h := hMargin hx hy hxy
    change b*x-a*φ x < b*y-a*φ y
    linarith [mul_pos hη (sub_pos.mpr hxy)]
  have hK : IsOpen K := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨l,u,hl,hu,hLU⟩ := graphSwitch_exists_local_interval hJ hx
    have hlu := hl.trans hu
    have hImg := (hτC.mono hLU).image_Ioo_of_strictMonoOn hlu.le (hτStrict.mono hLU)
    refine ⟨Ioo (τ l) (τ u),hImg ▸ image_mono (Ioo_subset_Icc_self.trans hLU),isOpen_Ioo,?_⟩
    exact ⟨hτStrict (hLU ⟨le_rfl,hlu.le⟩) hx hl,hτStrict hx (hLU ⟨hlu.le,le_rfl⟩) hu⟩
  let θ (u : ℝ) := if h : u ∈ K then h.choose else 0
  have hθ (u : ℝ) (hu : u ∈ K) : θ u ∈ J ∧ τ (θ u) = u := by
    rw [show θ u = hu.choose from dite_eq_left hu]
    exact hu.choose_spec
  have hθτ (x : ℝ) (hx : x ∈ J) : θ (τ x) = x := by
    obtain ⟨hJ',he⟩ := hθ _ (mem_image_of_mem τ hx)
    exact hτStrict.injOn hJ' hx he
  have hSecant (x y : ℝ) (hx : x ∈ J) (hy : y ∈ J) : η * dist x y ≤ dist (τ x) (τ y) := by
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm x y,dist_comm (τ x) (τ y)]
      exact this y x hy hx (le_of_not_ge hxy)
    rcases hxy.eq_or_lt with rfl | hxy
    · simp
    · have h' := hMargin hx hy hxy
      rw [dist_comm x y,dist_comm (τ x) (τ y),Real.dist_eq, Real.dist_eq,
        abs_of_pos (sub_pos.mpr hxy),abs_of_pos (sub_pos.mpr (hτStrict hx hy hxy))]
      change η * (y-x) ≤ (b*y-a*φ y)-(b*x-a*φ x)
      linarith
  have hθL : LipschitzOnWith (Real.toNNReal η⁻¹) θ K := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hη.le)]
    have h := hSecant (θ u) (θ v) (hθ u hu).1 (hθ v hv).1
    rw [(hθ u hu).2,(hθ v hv).2] at h
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hη).mpr (by simpa only [mul_comm] using h)
  let ℓ (x : ℝ) := (a*x+b*φ x)/(a^2+b^2)
  let ψ := ℓ ∘ θ
  have hL (x y : ℝ) (hx : x ∈ J) (hy : y ∈ J) :
      dist (ℓ x) (ℓ y) ≤ ((|a|+|b| * (L : ℝ))/(a^2+b^2))*dist x y := by
    rw [Real.dist_eq]
    change |(a*x+b*φ x)/(a^2+b^2)-(a*y+b*φ y)/(a^2+b^2)| ≤ _
    rw [← sub_div,abs_div,abs_of_pos hNorm]
    have he : (a*x+b*φ x)-(a*y+b*φ y)=a*(x-y)+b*(φ x-φ y) := by ring
    rw [he,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hNorm.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,← Real.dist_eq,← Real.dist_eq]
    calc
      |a| * dist x y+|b| * dist (φ x) (φ y) ≤
        |a| * dist x y+|b| * ((L : ℝ)*dist x y) := by
          gcongr
          exact hφ.dist_le_mul x hx y hy
      _ = _ := by ring
  have hLC : 0 ≤ (|a|+|b| * (L : ℝ))/(a^2+b^2) :=
    div_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) L.coe_nonneg)) hNorm.le
  have hψL : LipschitzOnWith (Real.toNNReal (((|a|+|b| * (L : ℝ))/(a^2+b^2))*η⁻¹)) ψ K := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [Real.coe_toNNReal _ (mul_nonneg hLC (inv_nonneg.mpr hη.le)),mul_assoc]
    have h := hθL.dist_le_mul u hu v hv
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hη.le)] at h
    exact (hL _ _ (hθ u hu).1 (hθ v hv).1).trans (mul_le_mul_of_nonneg_left h hLC)
  refine ⟨hNorm,hK,θ,ψ,hθL,hψL,hθ,fun x hx ↦ ⟨hθτ x hx,by simp [ψ,ℓ,hθτ x hx]⟩,?_⟩
  intro p hp hu
  let w := graphSwitchCoordinates a b p
  let x := θ w.1
  let t := w.2 - ψ w.1
  have hWx : graphSwitchCoordinates a b (x,φ x) = (w.1,ψ w.1) :=
    Prod.ext (hθ _ hu).2 rfl
  have hpEq : p = (x+a*t,φ x+b*t) := by
    apply (graphSwitchHomeomorph a b hNorm).injective
    change w = graphSwitchCoordinates a b (x+a*t,φ x+b*t)
    rw [graphSwitchCoordinates_line a b hNorm (x,φ x) t,hWx]
    apply Prod.ext
    · rfl
    · dsimp [t]
      ring
  have hpx : p.1 = x+a*t := congrArg Prod.fst hpEq
  have hpy : p.2 = φ x+b*t := congrArg Prod.snd hpEq
  have hXt : x+a*t ∈ J := hpx ▸ hp
  have hi := graphSwitch_displacement_side hη hMargin hVertical (hθ _ hu).1 hXt
  have hSide : (φ p.1 < p.2 ↔ 0 < t) ∧ (φ p.1 ≤ p.2 ↔ 0 ≤ t) := by
    rw [hpx,hpy]
    exact hi
  exact ⟨hSide.1.trans sub_pos,hSide.2.trans sub_nonneg⟩

end LeanGeometry.Ilmanen1995
