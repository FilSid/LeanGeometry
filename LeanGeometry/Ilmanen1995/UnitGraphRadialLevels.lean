module

public import LeanGeometry.Ilmanen1995.UnitGraphEstimates
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Radial levels on regular component graphs

Consequences of the whole graph estimate (23) for the regular disks used on
p. 24 of Ilmanen (1995). No extension, convexity or connectedness of the
parameter domain is assumed. These are not punctured graphs of Lemma 12.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology InnerProductGeometry
open scoped ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z : Set E} {p : E} {L : Submodule ℝ E} {H : L → E} {r s δ ρ : ℝ} {Ω : Set L}

/-- The data used for radial slicing, on the open domain from (23). -/
public structure IsGraphRadialDomain (Z : Set E) (p : E) {L : Submodule ℝ E}
    (H : L → E) (s δ : ℝ) (Ω : Set L) : Prop where
  dim : Module.finrank ℝ L = 2
  center : H 0 = 0
  pos : 0 < s
  small : δ ≤ 1 / 4
  isOpen : IsOpen Ω
  covers : Metric.ball (0 : L) (s / 2) ⊆ Ω
  image : (fun a : L ↦ p + (a : E) + H a) '' Ω = Z ∩ Metric.ball p s
  smooth : ContDiffOn ℝ ∞ H Ω
  normal : ∀ a ∈ Ω, H a ∈ Lᗮ
  slope : ∀ a ∈ Ω, ‖fderiv ℝ H a‖ ≤ δ

/-- The slope alone suffices; the two positive scales need no comparison. -/
public theorem HasGraphEstimateOnBall.exists_radialDomain
    (h : HasGraphEstimateOnBall Z p L H r s δ) (hr : 0 < r) (hs : 0 < s)
    (hδ : δ ≤ 1 / 4) : ∃ Ω, IsGraphRadialDomain Z p H s δ Ω := by
  obtain ⟨hd, hz, _, Ω, ho, hi, _, he, hc, hn, hb⟩ := h
  refine ⟨Ω, hd, hz, hs, hδ, ho, hi, he, hc, hn, ?_⟩
  intro a ha
  refine le_trans ?_ (hb a ha a ha a ha a ha)
  exact le_trans (le_trans (le_add_of_nonneg_left (by positivity))
    (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right
      (mul_nonneg hr.le (ContinuousLinearMap.opNorm_nonneg _)))

/-- Squared ambient distance, pulled back by the actual graph map. -/
@[expose] public noncomputable def graphRadiusSq (p : E) (H : L → E) (a : L) : ℝ :=
  dist (p + (a : E) + H a) p ^ 2

/-- Graph map on rescaled directions. For a positive ray solution `R`,
restrict this map to the unit circle of `L`. -/
@[expose] public noncomputable def graphRayPoint (p : E) (H : L → E) (R : L → ℝ) (u : L) : E :=
  p + ((R u • u : L) : E) + H (R u • u)

namespace IsGraphRadialDomain

variable (g : IsGraphRadialDomain Z p H s δ Ω) {a u : L} {t : ℝ}
include g

private theorem smoothAt (ha : a ∈ Ω) : ContDiffAt ℝ ∞ H a :=
  g.smooth.contDiffAt (g.isOpen.mem_nhds ha)

private theorem graphAt (ha : a ∈ Ω) : ContDiffAt ℝ ∞ (fun b : L ↦ p + (b : E) + H b) a :=
  (contDiffAt_const.add L.subtypeL.contDiff.contDiffAt).add (g.smoothAt ha)

private theorem radiusAt (ha : a ∈ Ω) : ContDiffAt ℝ ∞ (graphRadiusSq p H) a := by
  unfold graphRadiusSq
  simp only [dist_eq_norm]
  exact ((g.graphAt ha).sub contDiffAt_const).norm_sq ℝ

private theorem pythagoras (ha : a ∈ Ω) : graphRadiusSq p H a = ‖a‖ ^ 2 + ‖H a‖ ^ 2 := by
  rw [graphRadiusSq, dist_eq_norm, add_assoc, add_sub_cancel_left, sq, sq, sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    ((L.mem_orthogonal _).mp (g.normal a ha) a a.property)

private theorem innerHeight (ha : ‖a‖ < s / 2) : ‖H a‖ ≤ δ * ‖a‖ := by
  have h := (convex_ball (0 : L) (s / 2)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := H) (fun _ hx ↦ (g.smoothAt (g.covers hx)).differentiableAt (by simp))
    (fun _ hx ↦ g.slope _ (g.covers hx)) (Metric.mem_ball_self (half_pos g.pos))
    (mem_ball_zero_iff.mpr ha)
  simpa only [g.center, sub_zero] using h

private theorem height (ha : a ∈ Ω) : ‖H a‖ ≤ 2 * ‖a‖ := by
  by_cases hi : ‖a‖ < s / 2
  · exact (g.innerHeight hi).trans (mul_le_mul_of_nonneg_right
      (g.small.trans (by norm_num)) (norm_nonneg _))
  have hm : p + (a : E) + H a ∈ Z ∩ Metric.ball p s := g.image ▸ ⟨a, ha, rfl⟩
  have hb := Metric.mem_ball.mp hm.2
  have he := g.pythagoras ha
  unfold graphRadiusSq at he
  have hl : ‖H a‖ ≤ dist (p + (a : E) + H a) p :=
    (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp (he.symm ▸ le_add_of_nonneg_left (sq_nonneg _))
  exact hl.trans (hb.le.trans (by linarith))

private theorem formula (ha : a ∈ Ω) (v : L) :
    fderiv ℝ (graphRadiusSq p H) a v =
      2 * ⟪a, v⟫ + 2 * ⟪H a, fderiv ℝ H a v⟫ := by
  have he : graphRadiusSq p H =ᶠ[𝓝 a] fun b ↦ ‖b‖ ^ 2 + ‖H b‖ ^ 2 := by
    filter_upwards [g.isOpen.mem_nhds ha] with b hb using g.pythagoras hb
  have h := (hasStrictFDerivAt_norm_sq a).hasFDerivAt.add
    ((g.smoothAt ha).differentiableAt (by simp)).hasFDerivAt.norm_sq
  rw [(h.congr_of_eventuallyEq he).fderiv]
  simp [two_mul]

private theorem bound (ha : a ∈ Ω) (v : L) : ‖fderiv ℝ H a v‖ ≤ δ * ‖v‖ :=
  ((fderiv ℝ H a).le_opNorm v).trans (mul_le_mul_of_nonneg_right (g.slope a ha) (norm_nonneg _))

/-- Quantitative outward derivative on the *whole* domain, including any
part outside the guaranteed inner disk. -/
public theorem radial_lower (ha : a ∈ Ω) :
    ‖a‖ ^ 2 ≤ fderiv ℝ (graphRadiusSq p H) a a := by
  rw [g.formula ha, real_inner_self_eq_norm_sq]
  have h := (abs_real_inner_le_norm (H a) (fderiv ℝ H a a)).trans
    (mul_le_mul (g.height ha) ((g.bound ha a).trans
      (mul_le_mul_of_nonneg_right g.small (norm_nonneg _))) (norm_nonneg _) (by positivity))
  linarith only [(abs_le.mp h).1]

/-- Every noncentral point is regular for the squared-distance function. -/
public theorem regular (ha : a ∈ Ω) (hz : a ≠ 0) :
    ContDiffAt ℝ ∞ (graphRadiusSq p H) a ∧
    0 < fderiv ℝ (graphRadiusSq p H) a a ∧ fderiv ℝ (graphRadiusSq p H) a ≠ 0 := by
  have hp := (pow_pos (norm_pos_iff.mpr hz) 2).trans_le (g.radial_lower ha)
  refine ⟨g.radiusAt ha, hp, fun he ↦ ?_⟩
  rw [he] at hp
  exact lt_irrefl _ hp

/-- Every positive squared distance is a regular value on the graph domain. -/
public theorem surjective_of_pos (ha : a ∈ Ω) (hp : 0 < graphRadiusSq p H a) :
    Surjective (fderiv ℝ (graphRadiusSq p H) a) := by
  have hn : a ≠ 0 := by
    intro he
    simp [graphRadiusSq, he, g.center] at hp
  have hd := (g.regular ha hn).2.1
  intro y
  refine ⟨(y / fderiv ℝ (graphRadiusSq p H) a a) • a, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hd.ne']

private theorem rayDeriv (ha : t • u ∈ Ω) :
    HasDerivAt (fun z : ℝ ↦ graphRadiusSq p H (z • u))
      (fderiv ℝ (graphRadiusSq p H) (t • u) u) t := by
  have h := (hasDerivAt_id' t).smul_const u
  rw [one_smul] at h
  exact ((g.radiusAt ha).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h

/-- On any ray parametrized with any nonzero velocity, the derivative
at positive times is at least `t * ‖u‖²`. -/
public theorem ray_lower (ht : 0 < t) (ha : t • u ∈ Ω) :
    t * ‖u‖ ^ 2 ≤ deriv (fun z : ℝ ↦ graphRadiusSq p H (z • u)) t := by
  rw [(g.rayDeriv ha).deriv]
  have h := g.radial_lower ha
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow, sq t, mul_assoc, map_smul,
    smul_eq_mul] at h
  exact le_of_mul_le_mul_left h ht

/-- Strict outward increase at every positive time still in the domain. -/
public theorem ray_pos (hu : u ≠ 0) (ht : 0 < t) (ha : t • u ∈ Ω) :
    0 < deriv (fun z : ℝ ↦ graphRadiusSq p H (z • u)) t :=
  (mul_pos ht (pow_pos (norm_pos_iff.mpr hu) 2)).trans_le (g.ray_lower ht ha)

private theorem root_le (hρ : 0 < ρ) (ha : a ∈ Ω) (he : graphRadiusSq p H a = ρ ^ 2) :
    ‖a‖ ≤ ρ := by
  rw [g.pythagoras ha] at he
  exact (sq_le_sq₀ (norm_nonneg _) hρ.le).mp (he ▸ le_add_of_nonneg_right (sq_nonneg _))

/-- Every projected half-line meets the ambient sphere once on the graph.
Uniqueness is over the whole open graph domain. -/
public theorem existsUnique_ray (hρ : 0 < ρ) (hs : ρ < s / 2) (hu : u ≠ 0) :
    ∃! t : ℝ, 0 < t ∧ t • u ∈ Ω ∧ graphRadiusSq p H (t • u) = ρ ^ 2 := by
  let b := ρ / ‖u‖
  have hn := norm_pos_iff.mpr hu
  have hb : 0 < b := div_pos hρ hn
  have hm (x : ℝ) (hx : x ∈ Icc 0 b) : x • u ∈ Ω := by
    apply g.covers
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hx.1]
    exact ((le_div_iff₀ hn).mp hx.2).trans_lt hs
  let f := fun x : ℝ ↦ graphRadiusSq p H (x • u)
  have hc : ContinuousOn f (Icc 0 b) := fun x hx ↦
    (g.rayDeriv (hm x hx)).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Icc 0 b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc ?_
    intro x hx
    rw [interior_Icc] at hx
    exact g.ray_pos hu hx.1 (hm x (Ioo_subset_Icc_self hx))
  have hz : f 0 = 0 := by simp [f, graphRadiusSq, g.center]
  have hlast : ρ ^ 2 ≤ f b := by
    dsimp only [f]
    rw [g.pythagoras (hm b (right_mem_Icc.mpr hb.le)), norm_smul,
      Real.norm_of_nonneg hb.le, show b * ‖u‖ = ρ from div_mul_cancel₀ _ hn.ne']
    exact le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hb.le hc
    (show ρ ^ 2 ∈ Icc (f 0) (f b) from ⟨hz.symm ▸ sq_nonneg _, hlast⟩)
  have hp : 0 < x := hx.1.lt_of_ne (by
    intro h
    subst x
    exact (pow_pos hρ 2).ne (hz.symm.trans he))
  refine ⟨x, ⟨hp, hm x hx, he⟩, ?_⟩
  rintro y ⟨hy, hyΩ, hye⟩
  have hl := g.root_le hρ hyΩ hye
  rw [norm_smul, Real.norm_of_nonneg hy.le] at hl
  exact hmono.injOn ⟨hy.le, (le_div_iff₀ hn).mpr hl⟩ hx (hye.trans he.symm)

/-- The positive ray parameter extends smoothly to all nonzero vectors,
not just to unit directions. -/
public theorem smooth_ray (hρ : 0 < ρ) (hs : ρ < s / 2) :
    ∃ R : L → ℝ, ∀ u ≠ 0, ContDiffAt ℝ ∞ R u ∧
      0 < R u ∧ R u • u ∈ Ω ∧ graphRadiusSq p H (R u • u) = ρ ^ 2 := by
  classical
  let R := fun u : L ↦ if hu : u ≠ 0 then (g.existsUnique_ray hρ hs hu).choose else 0
  have hr (u : L) (hu : u ≠ 0) : 0 < R u ∧ R u • u ∈ Ω ∧
      graphRadiusSq p H (R u • u) = ρ ^ 2 := by
    dsimp only [R]
    rw [dite_eq_left hu]
    exact (g.existsUnique_ray hρ hs hu).choose_spec.1
  refine ⟨R, fun u hu ↦ ⟨?_, hr u hu⟩⟩
  let : FiniteDimensional ℝ L := FiniteDimensional.of_finrank_pos (by rw [g.dim]; norm_num)
  let G (q : L × ℝ) := graphRadiusSq p H (q.2 • q.1)
  obtain ⟨ht, hm, he⟩ := hr u hu
  have hG : ContDiffAt ℝ ∞ G (u, R u) :=
    (g.radiusAt hm).comp (f := fun q : L × ℝ ↦ q.2 • q.1) (u, R u)
      (contDiffAt_snd.smul contDiffAt_fst)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hi : (fderiv ℝ G (u, R u) ∘L .inr ℝ L ℝ).IsInvertible := by
    have h₁ := (hG.differentiableAt hn).hasFDerivAt.comp (R u) (hasFDerivAt_prodMk_right u (R u))
    have h₂ := g.rayDeriv hm
    have hd := g.ray_pos hu ht hm
    rw [h₂.deriv] at hd
    rw [h₁.unique (hasDerivAt_iff_hasFDerivAt.mp h₂)]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd.ne'), ?_⟩
    ext
    simp
  let ψ := hG.implicitFunction hn hi
  have hψ : ContDiffAt ℝ ∞ ψ u := hG.contDiffAt_implicitFunction hn hi
  have hψu : ψ u = R u := hG.implicitFunction_apply_self hn hi
  have hp : ∀ᶠ v in 𝓝 u, 0 < ψ v := hψ.continuousAt.eventually (lt_mem_nhds (hψu.symm ▸ ht))
  have hΩ : ∀ᶠ v in 𝓝 u, ψ v • v ∈ Ω :=
    (hψ.continuousAt.smul continuousAt_id).eventually (g.isOpen.mem_nhds (by simpa [hψu]))
  refine hψ.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hu, hp, hΩ, hG.eventually_apply_implicitFunction hn hi]
    with v hv hvp hvm hve
  exact (g.existsUnique_ray hρ hs hv).unique (hr v hv) ⟨hvp, hvm, hve.trans he⟩

omit g in
private theorem angle_bound {x y : E} (hy : y ≠ 0) (hd : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (h : ‖x - y‖ ≤ 2 * δ * ‖x‖) :
    x ≠ 0 ∧ angle x y ≤ Real.arccos (1 - 4 * δ ^ 2) := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp [hy] at h
  refine ⟨hx, Real.arccos_le_arccos ?_⟩
  rw [le_div_iff₀ (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))]
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  rw [norm_sub_sq_real] at hs
  have hc : 0 ≤ 1 - 4 * δ ^ 2 := by nlinarith
  linarith only [hs, mul_nonneg hc (sq_nonneg (‖x‖ - ‖y‖)), sq_nonneg (δ * ‖y‖)]

/-- `w` is the projected tangent. Its radial speed is quadratic in the
slope, while lifting it off the plane costs one power of the slope. -/
private theorem tangent_close {v w : L} {b : ℝ}
    (hu : ‖u‖ = 1) (ht : 0 < t) (hi : ‖t • u‖ < s / 2) (hv : ⟪u, v⟫ = 0)
    (hw : w = t • v + b • u) (hk : fderiv ℝ (graphRadiusSq p H) (t • u) w = 0) :
    ‖(w : E) + fderiv ℝ H (t • u) w - t • (v : E)‖ ≤
      2 * δ * ‖(w : E) + fderiv ℝ H (t • u) w‖ := by
  have ha := g.covers (mem_ball_zero_iff.mpr hi)
  have hd := (ContinuousLinearMap.opNorm_nonneg _).trans (g.slope _ ha)
  have hh := g.innerHeight hi
  rw [norm_smul, Real.norm_of_nonneg ht.le, hu, mul_one] at hh
  have hs := g.bound ha w
  have hiw : ⟪u, w⟫ = b := by
    rw [hw, inner_add_right, real_inner_smul_right, hv, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu]
    ring
  rw [g.formula ha, real_inner_smul_left, hiw] at hk
  have hb : |b| ≤ δ ^ 2 * ‖w‖ := by
    apply le_of_mul_le_mul_left _ ht
    rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht,
      show t * b = -⟪H (t • u), fderiv ℝ H (t • u) w⟫ from by linarith only [hk], abs_neg]
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hh hs (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  let d := fderiv ℝ H (t • u) w
  have hl : ‖w‖ ≤ ‖(w : E) + d‖ + ‖d‖ := by
    rw [← Submodule.norm_coe]
    simpa using norm_sub_le ((w : E) + d) d
  have hsub : (w : E) - t • (v : E) = b • (u : E) := by
    rw [hw, Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
      add_sub_cancel_left]
  rw [add_sub_right_comm, hsub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, Submodule.norm_coe, hu, mul_one]
  change |b| + ‖d‖ ≤ 2 * δ * ‖(w : E) + d‖
  change ‖d‖ ≤ δ * ‖w‖ at hs
  linarith only [hb, hs, mul_le_mul_of_nonneg_left hl hd, mul_le_mul_of_nonneg_left hs hd,
    mul_le_mul_of_nonneg_right g.small (mul_nonneg hd (norm_nonneg w)),
    mul_nonneg hd (norm_nonneg w)]

private theorem tangent_angle {R : L → ℝ} (hρ : 0 < ρ) (hs : ρ < s / 2)
    (hr : ∀ x ≠ 0, ContDiffAt ℝ ∞ R x ∧ 0 < R x ∧
      R x • x ∈ Ω ∧ graphRadiusSq p H (R x • x) = ρ ^ 2)
    (hu : ‖u‖ = 1) {v : L} (hv : v ≠ 0) (ho : ⟪u, v⟫ = 0) :
    fderiv ℝ (graphRayPoint p H R) u v ≠ 0 ∧
    angle (fderiv ℝ (graphRayPoint p H R) u v) (v : E) ≤ Real.arccos (1 - 4 * δ ^ 2) := by
  have hne := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  obtain ⟨hc, ht, ha, he⟩ := hr u hne
  let A := fun x : L ↦ R x • x
  have hA := (hc.differentiableAt (by simp)).hasFDerivAt.smul (hasFDerivAt_id u)
  have hA' : DifferentiableAt ℝ A u := hA.differentiableAt
  let w := fderiv ℝ A u v
  have hw : w = R u • v + fderiv ℝ R u v • u := by
    dsimp only [w, A]
    rw [show fderiv ℝ (fun x ↦ R x • x) u = _ from hA.fderiv]
    rfl
  have hk : fderiv ℝ (graphRadiusSq p H) (R u • u) w = 0 := by
    have heq : graphRadiusSq p H ∘ A =ᶠ[𝓝 u] fun _ ↦ ρ ^ 2 := by
      filter_upwards [eventually_ne_nhds hne] with x hx using (hr x hx).2.2.2
    have hd := ((g.radiusAt ha).differentiableAt (by simp)).hasFDerivAt.comp
      (f := A) u hA'.hasFDerivAt
    have hz := hd.unique ((hasFDerivAt_const (ρ ^ 2) u).congr_of_eventuallyEq heq)
    exact DFunLike.congr_fun hz v
  have hT : fderiv ℝ (graphRayPoint p H R) u v = (w : E) + fderiv ℝ H (R u • u) w := by
    have hd := ((L.subtypeL.hasFDerivAt.comp u hA'.hasFDerivAt).const_add p).add
      (((g.smoothAt ha).differentiableAt (by simp)).hasFDerivAt.comp (f := A) u hA'.hasFDerivAt)
    exact DFunLike.congr_fun hd.fderiv v
  have hv' : (v : E) ≠ 0 := fun he ↦ hv (Subtype.ext he)
  have hb := g.tangent_close hu ht ((g.root_le hρ ha he).trans_lt hs) ho hw hk
  rw [hT, ← angle_smul_right_of_pos _ (v : E) ht]
  exact angle_bound (smul_ne_zero ht.ne' hv')
    ((ContinuousLinearMap.opNorm_nonneg _).trans (g.slope _ ha)) g.small hb

private theorem graph_inj {b : L} (ha : a ∈ Ω) (hb : b ∈ Ω)
    (he : p + (a : E) + H a = p + (b : E) + H b) : a = b := by
  let : FiniteDimensional ℝ L := FiniteDimensional.of_finrank_pos (by rw [g.dim]; norm_num)
  rw [add_assoc, add_assoc] at he
  have h := congrArg L.orthogonalProjectionOnto (add_left_cancel he)
  rwa [map_add, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (g.normal _ ha),
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (g.normal _ hb),
    add_zero, add_zero] at h

private theorem circle_bijOn {R : L → ℝ} (hρ : 0 < ρ) (hs : ρ < s / 2)
    (hr : ∀ x ≠ 0, ContDiffAt ℝ ∞ R x ∧ 0 < R x ∧
      R x • x ∈ Ω ∧ graphRadiusSq p H (R x • x) = ρ ^ 2) :
    BijOn (graphRayPoint p H R) (Metric.sphere 0 1) (Z ∩ Metric.sphere p ρ) := by
  have hn {v : L} (hv : v ∈ Metric.sphere (0 : L) 1) : v ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hv).trans_ne one_ne_zero)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨_, _, ha, he⟩ := hr x (hn hx)
    have hm : graphRayPoint p H R x ∈ Z ∩ Metric.ball p s := g.image ▸ ⟨_, ha, rfl⟩
    exact ⟨hm.1, Metric.mem_sphere.mpr ((sq_eq_sq₀ dist_nonneg hρ.le).mp he)⟩
  · intro x hx y hy he
    obtain ⟨_, htx, hax, _⟩ := hr x (hn hx)
    obtain ⟨_, hty, hay, _⟩ := hr y (hn hy)
    have h := g.graph_inj hax hay he
    have ht := congrArg norm h
    rw [norm_smul, norm_smul, Real.norm_of_nonneg htx.le, Real.norm_of_nonneg hty.le,
      mem_sphere_zero_iff_norm.mp hx, mem_sphere_zero_iff_norm.mp hy, mul_one, mul_one] at ht
    rw [ht] at h
    exact smul_right_injective _ hty.ne' h
  · rintro y ⟨hy, hyρ⟩
    have hdist := Metric.mem_sphere.mp hyρ
    have hm : y ∈ Z ∩ Metric.ball p s :=
      ⟨hy, Metric.mem_ball.mpr (hdist.trans_lt (hs.trans (half_lt_self g.pos)))⟩
    rw [← g.image] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    have ha0 : a ≠ 0 := by
      intro h
      simp [h, g.center] at hdist
      exact hρ.ne hdist
    have hp := norm_pos_iff.mpr ha0
    let v := ‖a‖⁻¹ • a
    have hv : v ∈ Metric.sphere (0 : L) 1 := by
      rw [mem_sphere_zero_iff_norm]
      simp only [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
    have hv' : ‖a‖ • v = a := smul_inv_smul₀ hp.ne' a
    have ht : R v = ‖a‖ := by
      refine (g.existsUnique_ray hρ hs (hn hv)).unique (hr v (hn hv)).2 ⟨hp, ?_, ?_⟩
      · rwa [hv']
      · rw [hv', graphRadiusSq, hdist]
    exact ⟨v, hv, by rw [graphRayPoint, ht, hv']⟩

/-- A smooth regular parametrization by the planar unit circle, with exactly
one point per projected ray and no other points of the support on the sphere.
The derivative in any nonzero tangent direction makes an angle of at most
`arccos (1 - 4 δ²)` with that planar tangent. -/
public theorem exists_smooth_circle (hρ : 0 < ρ) (hs : ρ < s / 2) :
    ∃ R : L → ℝ,
      (∀ u ≠ 0, ContDiffAt ℝ ∞ R u ∧ 0 < R u ∧ R u • u ∈ Ω ∧
        graphRadiusSq p H (R u • u) = ρ ^ 2 ∧ ContDiffAt ℝ ∞ (graphRayPoint p H R) u) ∧
      BijOn (graphRayPoint p H R) (Metric.sphere 0 1) (Z ∩ Metric.sphere p ρ) ∧
      ∀ u : L, ‖u‖ = 1 → ∀ v : L, v ≠ 0 → ⟪u, v⟫ = 0 →
        fderiv ℝ (graphRayPoint p H R) u v ≠ 0 ∧
        angle (fderiv ℝ (graphRayPoint p H R) u v) (v : E) ≤ Real.arccos (1 - 4 * δ ^ 2) := by
  obtain ⟨R, hr⟩ := g.smooth_ray hρ hs
  refine ⟨R, ?_, g.circle_bijOn hρ hs hr, fun _ hu _ hv ho ↦ g.tangent_angle hρ hs hr hu hv ho⟩
  intro u hu
  obtain ⟨hc, ht, ha, he⟩ := hr u hu
  exact ⟨hc, ht, ha, he, (g.graphAt ha).comp (f := fun x ↦ R x • x) u (hc.smul contDiffAt_id)⟩

end IsGraphRadialDomain

end LeanGeometry.Ilmanen1995
