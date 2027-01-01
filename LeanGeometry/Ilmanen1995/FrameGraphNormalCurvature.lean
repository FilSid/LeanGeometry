module

public import LeanGeometry.Ilmanen1995.QuantitativeComponentGraphs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normal curvature and the rough graph Hessian bound for (23)

Take the maximum of the norm of the normal second derivative over induced unit
vectors, not over the unit sphere for the product norm on the parameter plane.
The latter norm enters only on the analytic side of the estimate.
-/

namespace LeanGeometry.Ilmanen1995
open Filter Function Set Topology
open scoped InnerProductSpace Matrix
noncomputable section
local notation "P" => ℝ × ℝ
local notation "e₁" => ((1, 0) : P)
local notation "e₂" => ((0, 1) : P)
local notation "frame" => (![e₁, e₂] : Fin 2 → P)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Maximum absolute normal curvature of a regular plane chart. -/
@[expose] public def chartMaxNormalCurvature (F : P → E) (x : P) : ℝ :=
  sSup ((fun v ↦ ‖chartNormalHessian F x frame v v‖) '' {v | ‖fderiv ℝ F x v‖ = 1})

variable {F : P → E} {x : P}

/-- The maximum exists, including at flat points. -/
public theorem chartMaxNormalCurvature_spec (hi : Injective (fderiv ℝ F x)) :
    IsGreatest ((fun v ↦ ‖chartNormalHessian F x frame v v‖) '' {v | ‖fderiv ℝ F x v‖ = 1})
      (chartMaxNormalCurvature F x) := by
  let D := fderiv ℝ F x
  let S := {v | ‖D v‖ = 1}
  have hc : IsCompact S := by
    have he : Topology.IsClosedEmbedding D :=
      LinearMap.isClosedEmbedding_of_injective (f := D.toLinearMap) (LinearMap.ker_eq_bot.mpr hi)
    simpa [S, Set.preimage, Metric.sphere] using he.isCompact_preimage (isCompact_sphere (0 : E) 1)
  have hn : S.Nonempty := by
    have hp : 0 < ‖D e₁‖ := norm_pos_iff.mpr (by rw [← map_zero D]; exact hi.ne (by simp))
    refine ⟨‖D e₁‖⁻¹ • e₁, ?_⟩
    change ‖D _‖ = 1
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  let f := fun v ↦ ‖chartNormalHessian F x frame v v‖
  have hf : Continuous f := by
    unfold f chartNormalHessian
    fun_prop
  obtain ⟨v, hv, hm⟩ := hc.exists_isMaxOn hn hf.continuousOn
  have hg : IsGreatest (f '' S) (f v) := by
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hm hw
  change IsGreatest (f '' S) (sSup (f '' S))
  rwa [hg.csSup_eq]

public theorem chartMaxNormalCurvature_nonneg (hi : Injective (fderiv ℝ F x)) :
    0 ≤ chartMaxNormalCurvature F x := by
  obtain ⟨v, _, hv⟩ := (chartMaxNormalCurvature_spec hi).1
  rw [← hv]
  exact norm_nonneg _

/-- Homogeneous bound on the second fundamental form, measured in the induced metric. -/
public theorem norm_chartNormalHessian_self_le (hi : Injective (fderiv ℝ F x)) (v : P) :
    ‖chartNormalHessian F x frame v v‖ ≤ chartMaxNormalCurvature F x * ‖fderiv ℝ F x v‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv, chartNormalHessian]
  let D := fderiv ℝ F x
  have hp : 0 < ‖D v‖ := norm_pos_iff.mpr (by rw [← map_zero D]; exact hi.ne hv)
  let w := ‖D v‖⁻¹ • v
  have hw : ‖D w‖ = 1 := by
    rw [show w = _ from rfl, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have h : ‖chartNormalHessian F x frame w w‖ ≤ chartMaxNormalCurvature F x :=
    (chartMaxNormalCurvature_spec hi).2 ⟨w, hw, rfl⟩
  have hscale : chartNormalHessian F x frame v v =
      ‖D v‖ • ‖D v‖ • chartNormalHessian F x frame w w := by
    simp only [w, chartNormalHessian, map_smul, smul_apply, smul_smul]
    field_simp
    rw [one_smul]
  rw [hscale, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp.le]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hp.le) hp.le).trans_eq
    (by change _ = _ * ‖D v‖ ^ 2; ring)

omit [FiniteDimensional ℝ E] in
private theorem span_plane_image (D : P →L[ℝ] E) :
    Submodule.span ℝ (range fun i : Fin 2 ↦ D (frame i)) = LinearMap.range D.toLinearMap := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨frame i, rfl⟩
  rintro _ ⟨v, rfl⟩
  change D v ∈ _
  have h : v = v.1 • e₁ + v.2 • e₂ := by ext <;> simp
  rw [h]
  rw [map_add, map_smul, map_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- Invariance under a regular change of parameters. -/
public theorem chartMaxNormalCurvature_comp {φ : P → P} (hφ : ContDiffAt ℝ 2 φ x)
    (hF : ContDiffAt ℝ 2 F (φ x)) (hs : Surjective (fderiv ℝ φ x)) :
    chartMaxNormalCurvature (F ∘ φ) x = chartMaxNormalCurvature F (φ x) := by
  let D := fderiv ℝ F (φ x)
  let A := fderiv ℝ φ x
  have hd : fderiv ℝ (F ∘ φ) x = D.comp A :=
    fderiv_comp x (hF.differentiableAt (by norm_num)) (hφ.differentiableAt (by norm_num))
  have hr : LinearMap.range (D.comp A).toLinearMap = LinearMap.range D.toLinearMap := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨A v, rfl⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨a, rfl⟩ := hs v
      exact ⟨a, rfl⟩
  have hh (v : P) : chartNormalHessian (F ∘ φ) x frame v v =
      chartNormalHessian F (φ x) frame (A v) (A v) := by
    simp only [chartNormalHessian, span_plane_image, hd, hr, fderiv₂_chart_comp hφ hF, map_add]
    have hm : D (fderiv ℝ (fderiv ℝ φ) x v v) ∈ LinearMap.range D.toLinearMap := ⟨_, rfl⟩
    rw [(LinearMap.range D.toLinearMap).starProjection_orthogonal_apply_eq_zero hm, zero_add]
  unfold chartMaxNormalCurvature
  congr 1
  ext t
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [hd] at hv
    exact ⟨A v, hv, congrArg norm (hh v).symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, rfl⟩ := hs v
    rw [hd]
    exact ⟨w, hv, congrArg norm (hh w)⟩

variable (e : OrthonormalBasis (Fin 3) ℝ E) {u : P → ℝ}

section
omit [FiniteDimensional ℝ E]

private def graphBase : P →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e 0) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e 1)

private theorem graph_derivative (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (frameGraphParam e u) x = graphBase e + (fderiv ℝ u x).smulRight (e 2) :=
  ((graphBase e).hasFDerivAt.add (hu.hasFDerivAt.smul_const (e 2))).fderiv

private theorem graph_first (hu : DifferentiableAt ℝ u x) (v : P) :
    fderiv ℝ (frameGraphParam e u) x v = v.1 • e 0 + v.2 • e 1 + fderiv ℝ u x v • e 2 := by
  rw [graph_derivative e hu]
  rfl

private theorem graph_second (hu : ContDiffAt ℝ 2 u x) (a b : P) :
    fderiv ℝ (fderiv ℝ (frameGraphParam e u)) x a b = fderiv ℝ (fderiv ℝ u) x a b • e 2 := by
  let L := (ContinuousLinearMap.smulRightL ℝ P E).flip (e 2)
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : fderiv ℝ (frameGraphParam e u) =ᶠ[𝓝 x]
      fun y ↦ graphBase e + (L ∘ fderiv ℝ u) y := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact graph_derivative e (hy.differentiableAt (by norm_num))
  rw [he.fderiv_eq, ((L.hasFDerivAt.comp x hd.hasFDerivAt).const_add (graphBase e)).fderiv]
  rfl

public theorem injective_fderiv_frameGraphParam (hu : DifferentiableAt ℝ u x) :
    Injective (fderiv ℝ (frameGraphParam e u) x) := by
  apply LeftInverse.injective (g := frameCoord e)
  intro v
  rw [graph_first e hu]
  ext <;> simp [frameCoord, inner_add_right, real_inner_smul_right,
    orthonormal_iff_ite.mp e.orthonormal]

private theorem norm_frame_sq (a b c : ℝ) :
    ‖a • e 0 + b • e 1 + c • e 2‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    orthonormal_iff_ite.mp e.orthonormal]
  norm_num [sq]

private theorem graph_metric (hu : DifferentiableAt ℝ u x) (v : P) :
    ‖fderiv ℝ (frameGraphParam e u) x v‖ ^ 2 = v.1 ^ 2 + v.2 ^ 2 + (fderiv ℝ u x v) ^ 2 := by
  rw [graph_first e hu, norm_frame_sq]

private def graphConormal (u : P → ℝ) (x : P) :=
  (-fderiv ℝ u x e₁) • e 0 + (-fderiv ℝ u x e₂) • e 1 + (1 : ℝ) • e 2

private theorem graphConormal_mem (hu : DifferentiableAt ℝ u x) :
    graphConormal e u x ∈ (Submodule.span ℝ
      (range fun i : Fin 2 ↦ fderiv ℝ (frameGraphParam e u) x (frame i)))ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro w hw
  have hker : range (fun i : Fin 2 ↦ fderiv ℝ (frameGraphParam e u) x (frame i)) ⊆
      LinearMap.ker (innerSL ℝ (graphConormal e u x)).toLinearMap := by
    rintro _ ⟨i, rfl⟩
    change ⟪graphConormal e u x, fderiv ℝ (frameGraphParam e u) x (frame i)⟫_ℝ = 0
    rw [graph_first e hu]
    fin_cases i <;> simp [graphConormal, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
  exact (Submodule.span_le.mpr hker) hw

private theorem slope_sq (hs : ‖fderiv ℝ u x‖ ≤ quantitativeCGrad) {v : P} (hv : ‖v‖ = 1) :
    (fderiv ℝ u x v) ^ 2 ≤ (1/2 : ℝ) ^ 2 := by
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  simpa [hv, Real.norm_eq_abs, quantitativeCGrad] using ((fderiv ℝ u x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hs (norm_nonneg v))

private theorem graph_metric_unit_le (hu : DifferentiableAt ℝ u x)
    (hs : ‖fderiv ℝ u x‖ ≤ quantitativeCGrad) {v : P} (hv : ‖v‖ = 1) :
    ‖fderiv ℝ (frameGraphParam e u) x v‖ ^ 2 ≤ 9 / 4 := by
  rw [graph_metric e hu]
  have h1 : |v.1| ≤ 1 := by simpa [Real.norm_eq_abs, hv] using norm_fst_le v
  have h2 : |v.2| ≤ 1 := by simpa [Real.norm_eq_abs, hv] using norm_snd_le v
  nlinarith [slope_sq hs hv, sq_abs v.1, sq_abs v.2, abs_nonneg v.1, abs_nonneg v.2]

end

/-- The unnormalized graph normal pairs the geometric second fundamental form with
exactly the scalar Hessian; its length accounts for the normal projection loss. -/
private theorem graph_hessian_pairing (hu : ContDiffAt ℝ 2 u x) (a b : P) :
    ⟪graphConormal e u x, chartNormalHessian (frameGraphParam e u) x frame a b⟫_ℝ =
      fderiv ℝ (fderiv ℝ u) x a b := by
  unfold chartNormalHessian
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (graphConormal_mem e (hu.differentiableAt (by simp))),
    graph_second e hu]
  simp [graphConormal, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    orthonormal_iff_ite.mp e.orthonormal]

private theorem graph_hessian_diagonal_le (hu : ContDiffAt ℝ 2 u x)
    (hs : ‖fderiv ℝ u x‖ ≤ quantitativeCGrad) (v : P) :
    |fderiv ℝ (fderiv ℝ u) x v v| ≤ 3 / 2 * chartMaxNormalCurvature (frameGraphParam e u) x *
      ‖fderiv ℝ (frameGraphParam e u) x v‖ ^ 2 := by
  have hn : ‖graphConormal e u x‖ ≤ 3 / 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3/2)).mp
    unfold graphConormal
    rw [norm_frame_sq, neg_sq, neg_sq]
    linarith [slope_sq hs (v := e₁) (by simp [Prod.norm_def]),
      slope_sq hs (v := e₂) (by simp [Prod.norm_def])]
  rw [← graph_hessian_pairing e hu, mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hn
    (norm_chartNormalHessian_self_le (injective_fderiv_frameGraphParam e
      (hu.differentiableAt (by simp))) v) (norm_nonneg _) (by norm_num))

/-- Rough Hessian estimate on an existing orthonormal graph for (23).
Polarization uses the parallelogram identity in the ambient space, not in `ℝ × ℝ`. -/
public theorem norm_fderiv_fderiv_le_four_mul_chartMaxNormalCurvature
    (hu : ContDiffAt ℝ 2 u x) (hs : ‖fderiv ℝ u x‖ ≤ quantitativeCGrad) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 4 * chartMaxNormalCurvature (frameGraphParam e u) x := by
  let k := chartMaxNormalCurvature (frameGraphParam e u) x
  let D := fderiv ℝ (frameGraphParam e u) x
  let H := fderiv ℝ (fderiv ℝ u) x
  have hd := hu.differentiableAt (by simp)
  have hk : 0 ≤ k := chartMaxNormalCurvature_nonneg (injective_fderiv_frameGraphParam e hd)
  have h4 : 0 ≤ 4 * k := by positivity
  apply ContinuousLinearMap.opNorm_le_of_unit_norm h4
  intro a ha
  apply ContinuousLinearMap.opNorm_le_of_unit_norm h4
  intro b hb
  have hsym : H b a = H a b := (hu.isSymmSndFDerivAt (by simp)).eq b a
  have hid : 4 * H a b = H (a + b) (a + b) - H (a - b) (a - b) := by
    simp only [map_add, map_sub, add_apply, sub_apply, hsym]
    ring
  have hsum : ‖D (a + b)‖ ^ 2 + ‖D (a - b)‖ ^ 2 ≤ 9 := by
    rw [map_add, map_sub, parallelogram_law_with_norm ℝ]
    unfold D
    linarith [graph_metric_unit_le e hd hs ha, graph_metric_unit_le e hd hs hb]
  rw [Real.norm_eq_abs]
  change |H a b| ≤ 4 * k
  have hle : 4 * |H a b| ≤ 3 / 2 * k * 9 := by
    calc
      _ = |H (a + b) (a + b) - H (a - b) (a - b)| := by rw [← hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ |H (a + b) (a + b)| + |H (a - b) (a - b)| := abs_sub _ _
      _ ≤ 3 / 2 * k * ‖D (a + b)‖ ^ 2 + 3 / 2 * k * ‖D (a - b)‖ ^ 2 :=
        add_le_add (graph_hessian_diagonal_le e hu hs _) (graph_hessian_diagonal_le e hu hs _)
      _ ≤ _ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
  linarith

/-- At a horizontal point normal curvature is precisely the absolute scalar
second derivative on the Euclidean unit circle, and the maximum is attained. -/
public theorem chartMaxNormalCurvature_horizontal (hu : ContDiffAt ℝ 2 u x)
    (hz : fderiv ℝ u x = 0) :
    IsGreatest ((fun v ↦ |fderiv ℝ (fderiv ℝ u) x v v|) '' {v : P | v.1 ^ 2 + v.2 ^ 2 = 1})
      (chartMaxNormalCurvature (frameGraphParam e u) x) := by
  have hd := hu.differentiableAt (by simp)
  have hn := graphConormal_mem e hd
  simp only [graphConormal, hz, zero_apply, neg_zero, zero_smul, zero_add,
    one_smul] at hn
  have he (v : P) : ‖chartNormalHessian (frameGraphParam e u) x frame v v‖ =
      |fderiv ℝ (fderiv ℝ u) x v v| := by
    unfold chartNormalHessian
    rw [graph_second e hu, map_smul, Submodule.starProjection_eq_self_iff.mpr hn,
      norm_smul, e.orthonormal.norm_eq_one, mul_one, Real.norm_eq_abs]
  have hm (v : P) : ‖fderiv ℝ (frameGraphParam e u) x v‖ = 1 ↔ v.1 ^ 2 + v.2 ^ 2 = 1 := by
    have h := graph_metric e hd v
    simp [hz] at h
    constructor
    · intro h1
      rw [← h, h1, one_pow]
    · intro h1
      rw [h1] at h
      nlinarith [norm_nonneg (fderiv ℝ (frameGraphParam e u) x v)]
  simpa only [he, hm] using chartMaxNormalCurvature_spec (injective_fderiv_frameGraphParam e hd)

private theorem exists_graph_rotation (v : P) (hv : v.1 ^ 2 + v.2 ^ 2 = 1)
    (s : ℝ) (hs : s ^ 2 = 1) (u : P → ℝ) :
    ∃ (b : OrthonormalBasis (Fin 3) ℝ E) (A : P →L[ℝ] P),
      Bijective A ∧ A e₁ = v ∧ (∀ w, (A w).1 ^ 2 + (A w).2 ^ 2 = w.1 ^ 2 + w.2 ^ 2) ∧
      frameGraphParam b (fun w ↦ s * u (A w)) = frameGraphParam e u ∘ A := by
  let B : Fin 3 → E := ![v.1 • e 0 + v.2 • e 1, (-v.2) • e 0 + v.1 • e 1, s • e 2]
  have hB : Orthonormal ℝ B := by
    rw [orthonormal_iff_ite]
    intro i j
    have b0 : B 0 = v.1 • e 0 + v.2 • e 1 := rfl
    have b1 : B 1 = (-v.2) • e 0 + v.1 • e 1 := rfl
    have b2 : B 2 = s • e 2 := rfl
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.reduceFinMk, b0, b1, b2, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp e.orthonormal] <;>
      norm_num <;> linarith
  have htop : Submodule.span ℝ (range B) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hB.linearIndependent, Module.finrank_eq_card_basis e.toBasis])
  let A := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-v.2, v.1)
  have hA (w : P) : A w = (w.1 * v.1 - w.2 * v.2, w.1 * v.2 + w.2 * v.1) := by
    ext <;> simp [A, sub_eq_add_neg]
  have hsurj : Surjective A := by
    intro w
    refine ⟨(w.1 * v.1 + w.2 * v.2, w.2 * v.1 - w.1 * v.2), ?_⟩
    rw [hA]
    apply Prod.ext <;> dsimp <;> linarith only [congrArg (w.1 * ·) hv, congrArg (w.2 * ·) hv]
  refine ⟨OrthonormalBasis.mk hB htop.ge, A,
    ⟨(LinearMap.injective_iff_surjective (f := A.toLinearMap)).mpr hsurj, hsurj⟩,
    by simp [hA], ?_, ?_⟩
  · intro w
    rw [hA]
    dsimp
    linarith only [congrArg ((w.1 ^ 2 + w.2 ^ 2) * ·) hv]
  funext w
  simp only [comp_apply, frameGraphParam, OrthonormalBasis.coe_mk, hA]
  change w.1 • (v.1 • e 0 + v.2 • e 1) + w.2 • ((-v.2) • e 0 + v.1 • e 1) +
    (s * u _) • (s • e 2) = _
  rw [smul_smul, show ∀ a : ℝ, s * a * s = a by intro a; linarith only [congrArg (a * ·) hs]]
  module

/-- Choose an orthonormal frame for the same graph so that the *signed* second
coordinate derivative along the first axis equals the maximum absolute curvature.
The base change preserves the Euclidean metric, not necessarily the product norm. -/
public theorem exists_frameGraphParam_first_eq_chartMaxNormalCurvature
    (hu : ContDiffAt ℝ 2 u x) (hz : fderiv ℝ u x = 0) :
    ∃ (b : OrthonormalBasis (Fin 3) ℝ E) (A : P →L[ℝ] P) (y : P) (g : P → ℝ),
      Bijective A ∧ A y = x ∧ (∀ w, (A w).1 ^ 2 + (A w).2 ^ 2 = w.1 ^ 2 + w.2 ^ 2) ∧
      frameGraphParam b g = frameGraphParam e u ∘ A ∧ ContDiffAt ℝ 2 g y ∧
      fderiv ℝ g y = 0 ∧ fderiv ℝ (fderiv ℝ g) y e₁ e₁ = chartMaxNormalCurvature (frameGraphParam e u) x ∧
      chartMaxNormalCurvature (frameGraphParam b g) y = chartMaxNormalCurvature (frameGraphParam e u) x := by
  obtain ⟨v, hv, hk⟩ := (chartMaxNormalCurvature_horizontal e hu hz).1
  let d := fderiv ℝ (fderiv ℝ u) x v v
  obtain ⟨s, hs, hsd⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ s * d = |d| := by
    rcases le_total 0 d with h | h
    · exact ⟨1, by norm_num, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, by norm_num, by rw [neg_one_mul, abs_of_nonpos h]⟩
  obtain ⟨b, A, hbij, hvA, hiso, heq⟩ := exists_graph_rotation e v hv s hs u
  obtain ⟨y, hy⟩ := hbij.2 x
  let L := s • ContinuousLinearMap.id ℝ ℝ
  have hA : ContDiffAt ℝ 2 A y := A.contDiff.contDiffAt
  have hu' : ContDiffAt ℝ 2 u (A y) := by rwa [hy]
  have hL : ContDiffAt ℝ 2 L ((u ∘ A) y) := L.contDiff.contDiffAt
  have hcomp := hu'.comp y hA
  refine ⟨b, A, y, L ∘ (u ∘ A), hbij, hy, hiso, heq, hL.comp y hcomp, ?_, ?_, ?_⟩
  · rw [fderiv_comp y (hL.differentiableAt (by simp)) (hcomp.differentiableAt (by simp)),
      fderiv_comp y (hu'.differentiableAt (by simp)) (hA.differentiableAt (by simp)), hy, hz]
    simp
  · rw [fderiv₂_chart_comp hcomp hL, fderiv₂_chart_comp hA hu',
      show fderiv ℝ L = fun _ ↦ L from funext fun _ ↦ L.fderiv,
      show fderiv ℝ A = fun _ ↦ A from funext fun _ ↦ A.fderiv]
    simp only [fderiv_const_apply, zero_apply, map_zero, zero_add, add_zero, hvA, hy]
    exact hsd.trans hk
  · change frameGraphParam b (L ∘ (u ∘ A)) = _ at heq
    rw [heq, chartMaxNormalCurvature_comp hA, hy]
    · obtain ⟨Ω, hΩ, huΩ⟩ := hu'.contDiffOn le_rfl (by simp)
      exact (contDiffOn_frameGraphParam e huΩ).contDiffAt hΩ
    · rw [A.fderiv]
      exact hbij.2

/-- Transport the classical equation and curvature to the transformed domain.
The transformed domain need not be a ball in the product norm. -/
public theorem isClassicalShrinkerGraphOn_and_curvature_of_frame_change
    {b : OrthonormalBasis (Fin 3) ℝ E} {g : P → ℝ} {A : P →L[ℝ] P} {Ω : Set P}
    (ho : IsOpen Ω) (hu : IsClassicalShrinkerGraphOn u Ω) (hA : Bijective A)
    (heq : frameGraphParam b g = frameGraphParam e u ∘ A) :
    IsClassicalShrinkerGraphOn g (A ⁻¹' Ω) ∧
      ∀ y ∈ A ⁻¹' Ω, chartMaxNormalCurvature (frameGraphParam b g) y =
        chartMaxNormalCurvature (frameGraphParam e u) (A y) := by
  have hF := contDiffOn_frameGraphParam e hu.1
  have hmap : MapsTo A (A ⁻¹' Ω) Ω := fun _ hy ↦ hy
  have hAc : ContDiffOn ℝ 2 A (A ⁻¹' Ω) := A.contDiff.contDiffOn
  have hg : ContDiffOn ℝ 2 g (A ⁻¹' Ω) := by
    have h : g = (innerSL ℝ (b 2)) ∘ (frameGraphParam e u ∘ A) := by
      rw [← heq]
      funext w
      simp [frameGraphParam, inner_add_right, real_inner_smul_right,
        orthonormal_iff_ite.mp b.orthonormal]
    rw [h]
    exact (innerSL ℝ (b 2)).contDiff.comp_contDiffOn (hF.comp hAc hmap)
  constructor
  · refine isClassicalShrinkerGraphOn_of_reparam b (ho.preimage A.continuous) ho hg hF hAc
      hmap (fun y _ ↦ by rw [A.fderiv]; exact hA) (fun y hy ↦ ?_)
      (fun y _ ↦ congrFun heq y) (fun z hz ↦ ?_)
    · exact injective_fderiv_frameGraphParam e
        ((hu.1.contDiffAt (ho.mem_nhds (hmap hy))).differentiableAt (by simp))
    · exact (chartShrinkerResidual_frameGraphParam_eq_zero_iff e
        (hu.1.contDiffAt (ho.mem_nhds hz))).mpr (hu.2 z hz)
  · intro y hy
    rw [heq]
    exact chartMaxNormalCurvature_comp A.contDiff.contDiffAt
      (hF.contDiffAt (ho.mem_nhds (hmap hy))) (by rw [A.fderiv]; exact hA.2)

/-- Direct Hessian input to the analytic step, assuming the geometric doubling bound. -/
public theorem norm_fderiv_fderiv_le_eight_mul_of_curvature_doubling
    {Ω : Set P} {z : P} (ho : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hs : ∀ y ∈ Ω, ‖fderiv ℝ u y‖ ≤ quantitativeCGrad)
    (hk : ∀ y ∈ Ω, chartMaxNormalCurvature (frameGraphParam e u) y ≤
      2 * chartMaxNormalCurvature (frameGraphParam e u) z) :
    ∀ y ∈ Ω, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ 8 * chartMaxNormalCurvature (frameGraphParam e u) z := by
  intro y hy
  have h := norm_fderiv_fderiv_le_four_mul_chartMaxNormalCurvature e
    (hu.contDiffAt (ho.mem_nhds hy)) (hs y hy)
  linarith only [h, hk y hy]

end
end LeanGeometry.Ilmanen1995
