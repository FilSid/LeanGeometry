module

public import LeanGeometry.Ilmanen1995.FrameGraphNormalCurvature
import LeanGeometry.Ilmanen1995.MaterialSecondFundamental
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Maximum normal curvature of a regular support

All regular parametrizations into a projected surface chart yield the same
curvature. The maximum varies continuously, including at umbilic and flat points.
-/

namespace LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Matrix
noncomputable section
local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "e₁" => ((1, 0) : P)
local notation "e₂" => ((0, 1) : P)
local notation "frame" => (![e₁, e₂] : Fin 2 → P)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G F : P → E} {x : P} {V : Set P} {A U : Set E} {p : E →L[ℝ] P}

private theorem continuousAt_diagonal_normal_hessian (hG : ContDiffAt ℝ 2 G x)
    (hi : LinearIndependent ℝ (fun i ↦ D G x (frame i))) (v : P) :
    ContinuousAt (fun z : P × P ↦ chartNormalHessian G z.1 frame z.2 z.2) (x, v) := by
  have hc (u w : P) : ContinuousAt (fun z : P × P ↦ chartNormalHessian G z.1 frame u w)
      (x, v) := (continuousAt_chartNormalHessian hG frame u w hi).comp_of_eq
        continuousAt_fst rfl
  have h1 : ContinuousAt (fun z : P × P ↦ z.2.1) (x, v) := continuousAt_snd.fst
  have h2 : ContinuousAt (fun z : P × P ↦ z.2.2) (x, v) := continuousAt_snd.snd
  refine ((h1.smul ((h1.smul (hc e₁ e₁)).add (h2.smul (hc e₂ e₁)))).add
    (h2.smul ((h1.smul (hc e₁ e₂)).add (h2.smul (hc e₂ e₂))))).congr_of_eventuallyEq ?_
  apply Eventually.of_forall
  intro z
  have heq : z.2 = z.2.1 • e₁ + z.2.2 • e₂ := by ext <;> simp
  dsimp only
  conv_lhs => rw [heq]
  simp only [chartNormalHessian, map_add, map_smul, add_apply, smul_apply]
  rfl

/-- Continuity at a point of a regular chart. The upper bound is uniform on
a fixed compact sphere of parameter directions by homogeneity. -/
public theorem continuousAt_chartMaxNormalCurvature (hG : ContDiffAt ℝ 2 G x)
    (hi : LinearIndependent ℝ (fun i ↦ D G x (frame i)))
    (hinj : ∀ᶠ y in 𝓝 x, Injective (D G y)) : ContinuousAt (chartMaxNormalCurvature G) x := by
  have hix := hinj.self_of_nhds
  have hd := (hG.fderiv_right (m := 1) (by norm_num)).continuousAt
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨v, hv, hm⟩ := (chartMaxNormalCurvature_spec hix).1
    dsimp only at hm
    change ‖D G x v‖ = 1 at hv
    have hlt : a * ‖D G x v‖ ^ 2 < ‖chartNormalHessian G x frame v v‖ := by
      rwa [hv, hm, one_pow, mul_one]
    have h1 : ContinuousAt (fun y ↦ a * ‖D G y v‖ ^ 2) x :=
      continuousAt_const.mul ((hd.clm_apply continuousAt_const).norm.pow 2)
    have h2 := (continuousAt_chartNormalHessian hG frame v v hi).norm
    filter_upwards [hinj, h1.eventually_lt h2 hlt] with y hy hy'
    exact lt_of_mul_lt_mul_right (hy'.trans_le (norm_chartNormalHessian_self_le hy v))
      (sq_nonneg _)
  · intro b hb
    have hun : ∀ᶠ y in 𝓝 x, ∀ v ∈ sphere (0 : P) 1,
        ‖chartNormalHessian G y frame v v‖ < b * ‖D G y v‖ ^ 2 := by
      apply (isCompact_sphere (0 : P) 1).eventually_forall_of_forall_eventually
      intro v hv
      have hv0 : v ≠ 0 := by rintro rfl; simp at hv
      have hp : 0 < ‖D G x v‖ := norm_pos_iff.mpr (by rw [← map_zero (D G x)]; exact hix.ne hv0)
      have h1 := (continuousAt_diagonal_normal_hessian hG hi v).norm
      have h2 : ContinuousAt (fun z : P × P ↦ b * ‖D G z.1 z.2‖ ^ 2) (x, v) :=
        continuousAt_const.mul
          ((((hd.comp_of_eq continuousAt_fst rfl).clm_apply continuousAt_snd).norm).pow 2)
      exact h1.eventually_lt h2 ((norm_chartNormalHessian_self_le hix v).trans_lt
        (mul_lt_mul_of_pos_right hb (sq_pos_of_pos hp)))
    filter_upwards [hinj, hun] with y hy hy'
    obtain ⟨v, hv, hm⟩ := (chartMaxNormalCurvature_spec hy).1
    dsimp only at hm
    change ‖D G y v‖ = 1 at hv
    have hp : 0 < ‖v‖ := norm_pos_iff.mpr (by rintro rfl; simp at hv)
    have hw : ‖v‖⁻¹ • v ∈ sphere (0 : P) 1 := by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
        inv_mul_cancel₀ hp.ne']
    have hs := hy' _ hw
    have he : chartNormalHessian G y frame (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) =
        ‖v‖⁻¹ • ‖v‖⁻¹ • chartNormalHessian G y frame v v := by
      simp only [chartNormalHessian, map_smul, smul_apply]
    rw [he, map_smul, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), hv, mul_one, hm] at hs
    apply lt_of_mul_lt_mul_right _ (sq_nonneg ‖v‖⁻¹)
    linarith only [hs]

/-- Maximum normal curvature at a regular surface point. The set defining this
supremum is a singleton on a projected surface patch. -/
@[expose] public def supportMaxNormalCurvature (S : Set E) (q : E) : ℝ :=
  sSup {k | ∃ (F : P → E) (x : P), F x = q ∧ ContDiffAt ℝ 2 F x ∧
    Injective (D F x) ∧ (∀ᶠ y in 𝓝 x, F y ∈ S) ∧ chartMaxNormalCurvature F x = k}

private theorem chartMaxNormalCurvature_congr (h : F =ᶠ[𝓝 x] G) :
    chartMaxNormalCurvature F x = chartMaxNormalCurvature G x := by
  unfold chartMaxNormalCurvature chartNormalHessian
  simp only [h.fderiv_eq (𝕜 := ℝ), (h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]

/-- An arbitrary immersed parameter patch only needs local inclusion into the
support. Its projected coordinates necessarily give a regular parameter change. -/
public theorem IsProjectedSurfaceChart.chartMaxNormalCurvature_eq
    (hc : IsProjectedSurfaceChart A U p V G) (hG : ContDiffOn ℝ 2 G V)
    (hU : F x ∈ U) (hF : ContDiffAt ℝ 2 F x) (hi : Injective (D F x))
    (hA : ∀ᶠ y in 𝓝 x, F y ∈ A) :
    chartMaxNormalCurvature F x = chartMaxNormalCurvature G (p (F x)) := by
  let φ := p ∘ F
  have hφ : ContDiffAt ℝ 2 φ x := p.contDiff.contDiffAt.comp x hF
  have hcG : ContDiffAt ℝ 2 G (φ x) :=
    hG.contDiffAt (hc.2.1.mem_nhds (hc.regular.1 _ ⟨hA.self_of_nhds, hU⟩).1)
  have heq : F =ᶠ[𝓝 x] G ∘ φ := by
    filter_upwards [hA, hF.continuousAt.eventually (hc.1.mem_nhds hU)] with y hy hy'
    exact (hc.regular.1 _ ⟨hy, hy'⟩).2.symm
  have hinj : Injective (D φ x) := by
    rw [heq.fderiv_eq, fderiv_comp x (hcG.differentiableAt (by simp))
      (hφ.differentiableAt (by simp))] at hi
    exact fun _ _ h ↦ hi (congrArg (D G (φ x)) h)
  exact (chartMaxNormalCurvature_congr heq).trans (chartMaxNormalCurvature_comp hφ hcG
    ((LinearMap.injective_iff_surjective (f := (D φ x).toLinearMap)).mp hinj))

/-- The intrinsic definition agrees with any regular projected representative. -/
public theorem IsProjectedSurfaceChart.supportMaxNormalCurvature_eq
    (hc : IsProjectedSurfaceChart A U p V G) (hG : ContDiffOn ℝ 2 G V)
    {q : E} (hq : q ∈ A ∩ U) :
    supportMaxNormalCurvature A q = chartMaxNormalCurvature G (p q) := by
  obtain ⟨hp, he⟩ := hc.regular.1 _ hq
  unfold supportMaxNormalCurvature
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨G, p q, he, hG.contDiffAt (hc.2.1.mem_nhds hp), (hc.regular.2.2 _ hp).2.2.1,
      (eventually_mem_set.mpr (hc.2.1.mem_nhds hp)).mono fun y hy ↦
        (hc.regular.2.2 y hy).1.1, rfl⟩
  · rintro _ ⟨F, x, rfl, hF, hi, hA, rfl⟩
    exact (hc.chartMaxNormalCurvature_eq hG hq.2 hF hi hA).le

/-- Intrinsic curvature is continuous along the indicated surface, regardless
of whether it admits a global chart. -/
public theorem IsProjectedSurfaceChart.continuousWithinAt_supportMaxNormalCurvature
    (hc : IsProjectedSurfaceChart A U p V G) (hG : ContDiffOn ℝ 2 G V)
    {q : E} (hq : q ∈ A ∩ U) :
    ContinuousWithinAt (supportMaxNormalCurvature A) A q := by
  have hp := (hc.regular.1 _ hq).1
  have hV := hc.2.1.mem_nhds hp
  have ht := continuousAt_chartMaxNormalCurvature (hG.contDiffAt hV)
    (hc.regular.2.2 _ hp).2.2.2 (by
      filter_upwards [hV] with y hy
      exact (hc.regular.2.2 y hy).2.2.1)
  have h := (ht.comp p.continuous.continuousAt).continuousWithinAt (s := A)
  refine h.congr_of_eventuallyEq ?_ (hc.supportMaxNormalCurvature_eq hG hq)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hc.1.mem_nhds hq.2)]
    with y hy hy'
  exact hc.supportMaxNormalCurvature_eq hG ⟨hy, hy'⟩

variable [MeasurableSpace E] {Z : Measure (SurfaceVarifoldPoint E)} {q : E}

/-- Read off the intrinsic curvature in any immersed parametrization locally
contained in the support of a regular unit sheet. -/
public theorem HasUnitSmoothShrinkerGraphAt.chartMaxNormalCurvature_eq
    (hc : HasUnitSmoothShrinkerGraphAt Z U (F x)) (hF : ContDiffAt ℝ 2 F x)
    (hi : Injective (D F x)) (hA : ∀ᶠ y in 𝓝 x, F y ∈ (surfaceVarifoldMass Z).support) :
    chartMaxNormalCurvature F x = supportMaxNormalCurvature (surfaceVarifoldMass Z).support (F x) := by
  obtain ⟨_, _, _, _, _, h, hq, _, _, _, _, hG, _⟩ := hc
  have hs := hG.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  rw [h.supportMaxNormalCurvature_eq hs hq]
  exact h.chartMaxNormalCurvature_eq hs hq.2 hF hi hA

public theorem HasUnitSmoothShrinkerGraphAt.continuousWithinAt_supportMaxNormalCurvature
    (hc : HasUnitSmoothShrinkerGraphAt Z U q) :
    ContinuousWithinAt (supportMaxNormalCurvature (surfaceVarifoldMass Z).support)
      (surfaceVarifoldMass Z).support q := by
  obtain ⟨_, _, _, _, _, h, hq, _, _, _, _, hG, _⟩ := hc
  exact h.continuousWithinAt_supportMaxNormalCurvature (hG.of_le (by simp)) hq

variable [BorelSpace E] {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ} {τ : A → SurfacePlane E}
  {s : ℝ} {m : ℕ} {Y : Fin m → Measure (SurfaceVarifoldPoint E)}

/-- Continuity on the original open window, hence on the compact subset used
by the point selection argument. -/
public theorem HasLocalUnitComponents.continuousOn_supportMaxNormalCurvature
    (hc : HasLocalUnitComponents W θ q s Y) (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m) :
    ContinuousOn (supportMaxNormalCurvature (surfaceVarifoldMass (Y j)).support)
      ((surfaceVarifoldMass (Y j)).support ∩ ball q s) := by
  intro y hy
  exact (hc.smooth_graph hg j hy).continuousWithinAt_supportMaxNormalCurvature.mono inter_subset_left

/-- This identifies curvature throughout the selected portion of the chart.
No special choice of its coordinates, orientation or size is needed. -/
public theorem HasLocalUnitComponents.frameGraphParam_curvature
    (hc : HasLocalUnitComponents W θ q s Y) (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m)
    (e : OrthonormalBasis (Fin 3) ℝ E) {g : P → ℝ} (ho : IsOpen V) (h : ContDiffOn ℝ 2 g V)
    (hsub : frameGraphParam e g '' V ⊆ (surfaceVarifoldMass (Y j)).support)
    (hx : x ∈ V) (hx' : frameGraphParam e g x ∈ ball q s) :
    chartMaxNormalCurvature (frameGraphParam e g) x =
      supportMaxNormalCurvature (surfaceVarifoldMass (Y j)).support (frameGraphParam e g x) := by
  have hu := hc.smooth_graph hg j ⟨hsub (mem_image_of_mem _ hx), hx'⟩
  have hn := ho.mem_nhds hx
  refine hu.chartMaxNormalCurvature_eq ((contDiffOn_frameGraphParam e h).contDiffAt hn)
    (injective_fderiv_frameGraphParam e ((h.contDiffAt hn).differentiableAt (by simp))) ?_
  filter_upwards [hn] with y hy
  exact hsub (mem_image_of_mem _ hy)

end
end LeanGeometry.Ilmanen1995
