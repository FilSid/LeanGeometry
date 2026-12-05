module

public import LeanGeometry.Huisken1990.FirstVariation
public import LeanGeometry.MeanCurvatureFlow.Gaussian
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gaussian area variation, Huisken (1990), §3

The derivation below starts with the scalar area evolution and the usual closed
first-variation identity. The reference measure on the compact parameter space is
fixed in time. Multiplying by the moving area density `J` counts immersed sheets
with multiplicity. The normal is slot zero of a pointwise adapted frame.
-/

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace LeanGeometry.Huisken1990

variable {P E : Type*} [TopologicalSpace P] [CompactSpace P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma integrable_of_continuous_compact {μ : Measure P} [IsFiniteMeasure μ]
    {f : P → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompactSpace P] [MeasurableSpace P] [BorelSpace P] in
private lemma continuous_slice {G : Type*} [TopologicalSpace G] {I : Set ℝ} {u : ℝ × P → G}
    (hu : ContinuousOn u (I ×ˢ univ)) {s : ℝ} (hs : s ∈ I) : Continuous (fun p => u (s,p)) := by
  rw [← continuousOn_univ]
  exact hu.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨hs, trivial⟩)

/-- Differentiate on a compact parameter space, obtaining a dominating function from
joint continuity on a closed time slab. -/
private lemma hasDerivAt_mass {μ : Measure P} [IsFiniteMeasure μ] {l r t : ℝ}
    (hl : l < t) (hr : t < r) {u du : ℝ × P → ℝ}
    (hu : ContinuousOn u (Icc l r ×ˢ univ)) (hdu : ContinuousOn du (Icc l r ×ˢ univ))
    (hd : ∀ s ∈ Icc l r, ∀ p, HasDerivAt (fun v => u (v,p)) (du (s,p)) s) :
    HasDerivAt (fun s => ∫ p, u (s,p) ∂μ) (∫ p, du (t,p) ∂μ) t := by
  have ht : t ∈ Icc l r := ⟨hl.le, hr.le⟩
  have hb := (isCompact_Icc.prod (isCompact_univ (X := P))).bddAbove_image hdu.norm
  obtain ⟨B, hB⟩ := hb
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun s p => u (s,p))
    (F' := fun s p => du (s,p)) (bound := fun _ => B) (Icc_mem_nhds hl hr) ?_
    (integrable_of_continuous_compact (continuous_slice hu ht))
    (continuous_slice hdu ht).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · exact Filter.eventually_of_mem (Icc_mem_nhds hl hr) fun s hs => (continuous_slice hu hs).aestronglyMeasurable
  · exact ae_of_all _ fun p s hs => hB (mem_image_of_mem _ (show (s,p) ∈ Icc l r ×ˢ univ from ⟨hs,trivial⟩))
  · exact ae_of_all _ fun p s hs => hd s hs p

/-- The two Gaussian identities on pp. 288–289 have the same completion of the
square. Here `a` is `1/(2τ)` or `1`. The cancellation is proved by applying the
first variation to the ambient field `x ↦ w x • x`. -/
public theorem integral_gaussian_square_completion {n : ℕ} {μ : Measure P} [IsFiniteMeasure μ]
    {F N : P → E} {H J : P → ℝ} {w : E → ℝ} {a : ℝ}
    (frame : P → OrthonormalBasis (Fin (n + 1)) ℝ E) (hN : ∀ p, frame p 0 = N p)
    (hF : Continuous F) (hν : Continuous N) (hH : Continuous H) (hJ : Continuous J)
    (hw : ∀ x, HasFDerivAt w ((-a * w x) • innerSL ℝ x) x)
    (hfv : HasClosedFirstVariation μ F J H frame) :
    (∫ p, w (F p) * J p * (n * a + a * H p * ⟪F p, N p⟫_ℝ -
      a ^ 2 * ‖F p‖ ^ 2 - H p ^ 2) ∂μ) =
      -(∫ p, w (F p) * J p * (H p - a * ⟪F p, N p⟫_ℝ) ^ 2 ∂μ) := by
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun x => (hw x).continuousAt
  let diss := fun p => w (F p) * J p * (H p - a * ⟪F p, N p⟫_ℝ) ^ 2
  let div := fun p => J p * (n * w (F p) - a * w (F p) *
    (‖F p‖ ^ 2 - ⟪F p, N p⟫_ℝ ^ 2) - H p * (w (F p) * ⟪F p, N p⟫_ℝ))
  have hdiv : ∫ p, div p ∂μ = 0 := by
    have hw1 : ContDiff ℝ 1 w := contDiff_one_iff_hasFDerivAt.mpr
      ⟨_, (continuous_const.mul hwc).smul (innerSL ℝ).continuous, hw⟩
    convert hfv (fun x => w x • x) (hw1.smul contDiff_id) using 1
    apply integral_congr_ae
    filter_upwards with p
    rw [tangentialDivergence_weightedPosition (frame p) (hw _), hN, real_inner_smul_right]
    dsimp [div]
    simp only [real_inner_comm (N p) (F p)]
    ring
  calc
    _ = ∫ p, -diss p + a * div p ∂μ := by
      apply integral_congr_ae
      filter_upwards with p
      dsimp [diss, div]
      ring
    _ = _ := by
      have hd : Continuous diss := by dsimp [diss]; fun_prop
      have hv : Continuous div := by dsimp [div]; fun_prop
      rw [integral_add (f := fun p => -diss p) (g := fun p => a * div p)
          (integrable_of_continuous_compact hd.neg) (integrable_of_continuous_compact (continuous_const.mul hv)), integral_neg, integral_const_mul, hdiv]
      simp [diss]

/-- Analytic data on a compact time slab. `position` is measured from the kernel
center. `normal` and `meanCurvature` follow the convention **H** = −Hν. The
closed first variation is stated for every continuously differentiable ambient vector field.
Deriving it and the evolution of `area` from a smooth immersion is a separate
geometric step. -/
public structure SurfaceSlab (P E : Type*) [TopologicalSpace P] [MeasurableSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure P) (n : ℕ) (l r : ℝ) where
  position : ℝ × P → E
  normal : ℝ × P → E
  meanCurvature : ℝ × P → ℝ
  area : ℝ × P → ℝ
  position_cont : ContinuousOn position (Icc l r ×ˢ univ)
  normal_cont : ContinuousOn normal (Icc l r ×ˢ univ)
  curvature_cont : ContinuousOn meanCurvature (Icc l r ×ˢ univ)
  area_cont : ContinuousOn area (Icc l r ×ˢ univ)
  area_pos : ∀ s ∈ Icc l r, ∀ p, 0 < area (s,p)
  frame : ℝ → P → OrthonormalBasis (Fin (n + 1)) ℝ E
  frame_normal : ∀ s ∈ Icc l r, ∀ p, frame s p 0 = normal (s,p)
  firstVariation : ∀ s ∈ Icc l r, HasClosedFirstVariation μ (fun p => position (s,p))
    (fun p => area (s,p)) (fun p => meanCurvature (s,p)) (frame s)

namespace SurfaceSlab

variable {μ : Measure P} [IsFiniteMeasure μ] {n : ℕ} {l r t T : ℝ}

/-- Material velocity and area evolution. The original flow has `dilation = 0`;
the rescaled flow (4) has `dilation = 1`. -/
@[expose] public def Evolves (S : SurfaceSlab P E μ n l r) (dilation : ℝ) : Prop :=
  ∀ s ∈ Icc l r, ∀ p,
    HasDerivAt (fun v => S.position (v,p))
      ((-S.meanCurvature (s,p)) • S.normal (s,p) + dilation • S.position (s,p)) s ∧
    HasDerivAt (fun v => S.area (v,p))
      (((n : ℝ) * dilation - S.meanCurvature (s,p) ^ 2) * S.area (s,p)) s

/-- Gaussian area of the original surface at time `s`, based at terminal time `T`. -/
@[expose] public noncomputable def gaussianArea (S : SurfaceSlab P E μ n l r) (T s : ℝ) : ℝ :=
  ∫ p, backwardGaussian n T (S.position (s,p)) s * S.area (s,p) ∂μ

/-- Gaussian area in the rescaled coordinates of §2. -/
@[expose] public noncomputable def rescaledArea (S : SurfaceSlab P E μ n l r) (s : ℝ) : ℝ :=
  ∫ p, rescaledGaussian (S.position (s,p)) * S.area (s,p) ∂μ

/-- Theorem 3.1 on a slab with the closed first variation and material area law.
The signed normal component is ⟪F,ν⟫, making the square `(H - ⟪F,ν⟫/(2τ))²`. -/
public theorem hasDerivAt_gaussianArea (S : SurfaceSlab P E μ n l r) (flow : S.Evolves 0)
    (hl : l < t) (hr : t < r) (hT : r < T) :
    HasDerivAt (S.gaussianArea T)
      (-(∫ p, backwardGaussian n T (S.position (t,p)) t * S.area (t,p) *
        (S.meanCurvature (t,p) - (2 * (T-t))⁻¹ * ⟪S.position (t,p), S.normal (t,p)⟫_ℝ) ^ 2 ∂μ)) t := by
  let a := fun s : ℝ => (2 * (T-s))⁻¹
  let w := fun z : ℝ × P => backwardGaussian n T (S.position z) z.1
  let d := fun z : ℝ × P => w z * S.area z * (n * a z.1 + a z.1 * S.meanCurvature z *
    ⟪S.position z, S.normal z⟫_ℝ - a z.1 ^ 2 * ‖S.position z‖ ^ 2 - S.meanCurvature z ^ 2)
  have ht : t ∈ Icc l r := ⟨hl.le, hr.le⟩
  have ha (z : ℝ × P) (hz : z ∈ Icc l r ×ˢ (univ : Set P)) : 0 < T-z.1 := sub_pos.mpr (hz.1.2.trans_lt hT)
  have htau : ContinuousOn (fun z : ℝ × P => T-z.1) (Icc l r ×ˢ univ) := continuousOn_const.sub continuous_fst.continuousOn
  have hca : ContinuousOn (fun z : ℝ × P => a z.1) (Icc l r ×ˢ univ) := by
    apply (continuousOn_const.mul htau).inv₀
    exact fun z hz => mul_ne_zero (by norm_num) (ha z hz).ne'
  have hw : ContinuousOn w (Icc l r ×ˢ univ) := by
    dsimp [w, backwardGaussian]
    apply ContinuousOn.mul
    · apply (continuousOn_const.mul htau).rpow_const
      exact fun z hz => Or.inl (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') (ha z hz).ne')
    · apply ContinuousOn.rexp
      exact ((S.position_cont.norm.pow 2).neg.div (continuousOn_const.mul htau) (fun z hz => mul_ne_zero (by norm_num) (ha z hz).ne'))
  have hcF := S.position_cont
  have hcN := S.normal_cont
  have hcH := S.curvature_cont
  have hcJ := S.area_cont
  have hdm : HasDerivAt (S.gaussianArea T) (∫ p, d (t,p) ∂μ) t := by
    apply hasDerivAt_mass hl hr (hw.mul hcJ) (by
      exact (hw.mul hcJ).mul ((((continuousOn_const.mul hca).add ((hca.mul hcH).mul (hcF.inner hcN))).sub ((hca.pow 2).mul (hcF.norm.pow 2))).sub (hcH.pow 2)))
    intro s hs p
    obtain ⟨hvel,harea⟩ := flow s hs p
    simp only [zero_smul, add_zero, mul_zero, zero_sub] at hvel harea
    have hn : ‖S.normal (s,p)‖ = 1 := S.frame_normal s hs p ▸ (S.frame s p).orthonormal.norm_eq_one 0
    have hv : ‖(-S.meanCurvature (s,p)) • S.normal (s,p)‖ ^ 2 = S.meanCurvature (s,p) ^ 2 := by
      simp [norm_smul, hn, Real.norm_eq_abs, sq_abs]
    rw [← hv] at harea
    apply (hasDerivAt_backwardGaussian_mul_area n (hs.2.trans_lt hT) hvel harea).congr_deriv
    dsimp [d,w,a]
    rw [hv, real_inner_smul_right]
    field_simp [(sub_pos.mpr (hs.2.trans_lt hT)).ne']
    ring
  apply hdm.congr_deriv
  dsimp only [d, w, a]
  refine integral_gaussian_square_completion (w := fun x => backwardGaussian n T x t) (a := (2 * (T-t))⁻¹) (S.frame t) (S.frame_normal t ht)
    (continuous_slice hcF ht) (continuous_slice hcN ht) (continuous_slice hcH ht) (continuous_slice hcJ ht) ?_ (S.firstVariation t ht)
  intro x
  rw [show -(2 * (T-t))⁻¹ * backwardGaussian n T x t = -backwardGaussian n T x t / (2 * (T-t)) by ring]
  exact hasFDerivAt_backwardGaussian_space n T t x

/-- Corollary 3.2 with the rescaled material velocity, area law and closed first variation. -/
public theorem hasDerivAt_rescaledArea (S : SurfaceSlab P E μ n l r) (flow : S.Evolves 1)
    (hl : l < t) (hr : t < r) :
    HasDerivAt S.rescaledArea (-(∫ p, rescaledGaussian (S.position (t,p)) * S.area (t,p) *
      (S.meanCurvature (t,p) - ⟪S.position (t,p), S.normal (t,p)⟫_ℝ) ^ 2 ∂μ)) t := by
  let w := fun z : ℝ × P => rescaledGaussian (S.position z)
  let d := fun z : ℝ × P => w z * S.area z * (n + S.meanCurvature z *
    ⟪S.position z, S.normal z⟫_ℝ - ‖S.position z‖ ^ 2 - S.meanCurvature z ^ 2)
  have ht : t ∈ Icc l r := ⟨hl.le, hr.le⟩
  have hcF := S.position_cont
  have hcN := S.normal_cont
  have hcH := S.curvature_cont
  have hcJ := S.area_cont
  have hw : ContinuousOn w (Icc l r ×ˢ univ) := by
    exact ((hcF.norm.pow 2).neg.div_const 2).rexp
  have hdm : HasDerivAt S.rescaledArea (∫ p, d (t,p) ∂μ) t := by
    apply hasDerivAt_mass hl hr (hw.mul hcJ) (by
      exact (hw.mul hcJ).mul (((continuousOn_const.add (hcH.mul (hcF.inner hcN))).sub (hcF.norm.pow 2)).sub (hcH.pow 2)))
    intro s hs p
    obtain ⟨hvel,harea⟩ := flow s hs p
    simp only [one_smul, mul_one] at hvel harea
    have hn : ‖S.normal (s,p)‖ = 1 := S.frame_normal s hs p ▸ (S.frame s p).orthonormal.norm_eq_one 0
    have hv : ‖(-S.meanCurvature (s,p)) • S.normal (s,p)‖ ^ 2 = S.meanCurvature (s,p) ^ 2 := by
      simp [norm_smul, hn, Real.norm_eq_abs, sq_abs]
    rw [← hv] at harea
    apply (hasDerivAt_rescaledGaussian_mul_area n hvel harea).congr_deriv
    dsimp [d,w]
    rw [hv, real_inner_smul_right]
    ring
  apply hdm.congr_deriv
  simpa [d, w] using integral_gaussian_square_completion (w := rescaledGaussian) (a := 1)
    (S.frame t) (S.frame_normal t ht) (continuous_slice hcF ht) (continuous_slice hcN ht)
    (continuous_slice hcH ht) (continuous_slice hcJ ht)
    (fun x => by simpa using hasFDerivAt_rescaledGaussian x) (S.firstVariation t ht)

/-- Monotonicity of the backward Gaussian area throughout the open time slab. -/
public theorem antitoneOn_gaussianArea (S : SurfaceSlab P E μ n l r) (flow : S.Evolves 0)
    (hT : r < T) : AntitoneOn (S.gaussianArea T) (Ioo l r) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo _ _)
    (fun t ht => (S.hasDerivAt_gaussianArea flow ht.1 ht.2 hT).continuousAt.continuousWithinAt)
    (fun t ht => (S.hasDerivAt_gaussianArea flow (interior_subset ht).1 (interior_subset ht).2 hT).hasDerivWithinAt)
  intro t ht
  have h := interior_subset ht
  exact neg_nonpos.mpr (integral_nonneg fun p => mul_nonneg
    (mul_nonneg (backwardGaussian_pos n (h.2.trans hT) _).le (S.area_pos t ⟨h.1.le,h.2.le⟩ p).le) (sq_nonneg _))

/-- Monotonicity of the rescaled Gaussian area throughout the open time slab. -/
public theorem antitoneOn_rescaledArea (S : SurfaceSlab P E μ n l r) (flow : S.Evolves 1) :
    AntitoneOn S.rescaledArea (Ioo l r) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo _ _)
    (fun t ht => (S.hasDerivAt_rescaledArea flow ht.1 ht.2).continuousAt.continuousWithinAt)
    (fun t ht => (S.hasDerivAt_rescaledArea flow (interior_subset ht).1 (interior_subset ht).2).hasDerivWithinAt)
  intro t ht
  have h := interior_subset ht
  exact neg_nonpos.mpr (integral_nonneg fun p => mul_nonneg
    (mul_nonneg (rescaledGaussian_pos _).le (S.area_pos t ⟨h.1.le,h.2.le⟩ p).le) (sq_nonneg _))

end SurfaceSlab
end LeanGeometry.Huisken1990
