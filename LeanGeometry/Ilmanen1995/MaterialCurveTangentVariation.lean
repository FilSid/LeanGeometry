module

public import LeanGeometry.Ilmanen1995.PositiveMovingFrame
public import LeanGeometry.Ilmanen1995.MaterialSecondFundamental
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-! # Tangent-plane variation along an actual material curve -/

namespace LeanGeometry.Ilmanen1995

open Filter Function InnerProductSpace Set MeasureTheory
open scoped ContDiff InnerProductSpace Topology

local notation "Plane" => ℝ × ℝ
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The orthogonal projection onto the actual derivative range, defined
throughout a material chart. -/
@[expose] public noncomputable def chartRangeProjection (F : Plane → E) (x : Plane) : E →L[ℝ] E :=
  (LinearMap.range (fderiv ℝ F x).toLinearMap).starProjection

omit [FiniteDimensional ℝ E] in
private theorem span_range_basis_image_eq_range (D : Plane →L[ℝ] E)
    (b : Module.Basis (Fin 2) ℝ Plane) :
    Submodule.span ℝ (range fun i ↦ D (b i)) = LinearMap.range D.toLinearMap := by
  rw [Set.range_comp' D b]
  change Submodule.span ℝ (D.toLinearMap '' range b) = _
  rw [← Submodule.map_span, b.span_eq, Submodule.map_top]

private theorem starProjection_eq_sum_rankOne_of_orthonormal {v : Fin 2 → E}
    (hv : Orthonormal ℝ v) :
    (Submodule.span ℝ (range v)).starProjection = ∑ i, rankOne ℝ (v i) (v i) := by
  apply ContinuousLinearMap.ext
  intro z
  let L := Submodule.span ℝ (range v)
  let w := ∑ i, ⟪v i, z⟫_ℝ • v i
  have hw : w ∈ L := L.sum_mem fun i _ ↦ L.smul_mem _ (Submodule.subset_span (mem_range_self i))
  have hperp : z - w ∈ Lᗮ := by
    rw [Submodule.mem_orthogonal']
    intro x hx
    have hker : range v ⊆ LinearMap.ker (innerSL ℝ (z - w)).toLinearMap := by
      rintro _ ⟨i, rfl⟩
      change ⟪z - w, v i⟫_ℝ = 0
      rw [real_inner_comm (v i) (z - w), inner_sub_right, hv.inner_right_fintype, sub_self]
    exact (Submodule.span_le.mpr hker) hx
  simpa only [sum_apply, rankOne_apply] using (L.eq_starProjection_of_mem_orthogonal hw hperp)

/-- Differentiating the actual projection onto a moving orthonormal
frame depends only on the normal parts of the frame velocities. -/
public theorem norm_deriv_projection_le_two_sum_normal_frame_velocities
    (W : Fin 2 → ℝ → E) (t : ℝ) (hW : ∀ i, DifferentiableAt ℝ (W i) t)
    (hOrtho : ∀ᶠ s in 𝓝 t, Orthonormal ℝ (fun i ↦ W i s)) :
    let L (s : ℝ) := Submodule.span ℝ (range fun i ↦ W i s)
    let P (s : ℝ) := (L s).starProjection
    DifferentiableAt ℝ P t ∧
      ‖deriv P t‖ ≤ 2 * ∑ i, ‖(L t)ᗮ.starProjection (deriv (W i) t)‖ := by
  dsimp only
  let L (s : ℝ) := Submodule.span ℝ (range fun i ↦ W i s)
  let P (s : ℝ) := (L s).starProjection
  let dP := deriv P t
  let N (i : Fin 2) := (L t)ᗮ.starProjection (deriv (W i) t)
  have hRank (i : Fin 2) : DifferentiableAt ℝ (fun s ↦ rankOne ℝ (W i s) (W i s)) t := by
    let rank : E →L[ℝ] E →L[ℝ] E →L[ℝ] E := rankOne ℝ
    have hr : DifferentiableAt ℝ (fun v : E ↦ rank v) (W i t) := rank.differentiableAt
    have h := DifferentiableAt.fun_comp' t (f := W i) (g := fun v : E ↦ rank v) hr (hW i)
    exact h.clm_apply (hW i)
  have hP : DifferentiableAt ℝ P t := by
    apply (show DifferentiableAt ℝ (fun s ↦ ∑ i, rankOne ℝ (W i s) (W i s)) t by
      simpa only [Fin.sum_univ_two] using (hRank 0).fun_add (hRank 1)).congr_of_eventuallyEq
    filter_upwards [hOrtho] with s hs
    exact starProjection_eq_sum_rankOne_of_orthonormal hs
  have hId (v : E) : dP (P t v) + P t (dP v) = dP v := by
    have hPv := hP.hasDerivAt.clm_apply (hasDerivAt_const t v)
    have hId' : (fun s ↦ P s (P s v)) =ᶠ[𝓝 t] fun s ↦ P s v :=
      Eventually.of_forall fun s ↦
        (Submodule.starProjection_eq_self_iff).mpr ((L s).starProjection_apply_mem v)
    have h := (hP.hasDerivAt.clm_apply hPv).congr_of_eventuallyEq hId'.symm
    simpa only [map_zero, add_zero] using h.unique hPv
  have hPW (i : Fin 2) : dP (W i t) = N i := by
    have hEq : (fun s ↦ P s (W i s)) =ᶠ[𝓝 t] W i :=
      Eventually.of_forall fun s ↦ (Submodule.starProjection_eq_self_iff).mpr
        (Submodule.subset_span (mem_range_self i))
    have h := (hP.hasDerivAt.clm_apply (hW i).hasDerivAt).congr_of_eventuallyEq hEq.symm
    rw [show N i = deriv (W i) t - P t (deriv (W i) t) from (L t).starProjection_orthogonal_val _]
    exact eq_sub_of_add_eq (h.unique (hW i).hasDerivAt)
  have hSym (u v : E) : ⟪dP u, v⟫_ℝ = ⟪u, dP v⟫_ℝ := by
    have hu := hP.hasDerivAt.clm_apply (hasDerivAt_const t u)
    have hv := hP.hasDerivAt.clm_apply (hasDerivAt_const t v)
    have he : (fun s ↦ ⟪P s u, v⟫_ℝ) =ᶠ[𝓝 t] fun s ↦ ⟪u, P s v⟫_ℝ :=
      Eventually.of_forall fun s ↦ (L s).inner_starProjection_left_eq_right u v
    have h1 := (hu.inner ℝ (hasDerivAt_const t v)).congr_of_eventuallyEq he.symm
    have h2 := (hasDerivAt_const t u).inner ℝ hv
    simpa only [map_zero, add_zero, zero_add, inner_zero_left, inner_zero_right] using h1.unique h2
  have hExpand (v : E) : P t v = ∑ i, ⟪W i t, v⟫_ℝ • W i t := by
    have h := DFunLike.congr_fun (starProjection_eq_sum_rankOne_of_orthonormal hOrtho.self_of_nhds) v
    simpa only [sum_apply, rankOne_apply] using h
  have hFormula (v : E) :
      dP v = ∑ i, ⟪W i t, v⟫_ℝ • N i + ∑ i, ⟪N i, v⟫_ℝ • W i t := by
    calc
      _ = dP (P t v) + P t (dP v) := (hId v).symm
      _ = _ := by
        rw [hExpand v, hExpand (dP v), map_sum]
        simp only [map_smul, hPW, ← hSym]
  change DifferentiableAt ℝ P t ∧ ‖dP‖ ≤ 2 * ∑ i, ‖N i‖
  refine ⟨hP, dP.opNorm_le_bound (by positivity) fun v ↦ ?_⟩
  have hUnit (i : Fin 2) : ‖W i t‖ = 1 := hOrtho.self_of_nhds.norm_eq_one i
  have h1 (i : Fin 2) : ‖⟪W i t, v⟫_ℝ • N i‖ ≤ ‖N i‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [hUnit i, one_mul] using abs_real_inner_le_norm (W i t) v
  have h2 (i : Fin 2) : ‖⟪N i, v⟫_ℝ • W i t‖ ≤ ‖N i‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, hUnit i, mul_one]
    exact abs_real_inner_le_norm (N i) v
  rw [hFormula]
  calc
    _ ≤ (∑ i, ‖⟪W i t, v⟫_ℝ • N i‖) + ∑ i, ‖⟪N i, v⟫_ℝ • W i t‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
    _ ≤ (∑ i, ‖N i‖ * ‖v‖) + ∑ i, ‖N i‖ * ‖v‖ :=
      add_le_add (Finset.sum_le_sum fun i _ ↦ h1 i) (Finset.sum_le_sum fun i _ ↦ h2 i)
    _ = _ := by rw [← Finset.sum_mul]; ring


private theorem norm_chartNormalHessian_apply_frame_le_two
    (F : Plane → E) (x u : Plane) (b : Module.Basis (Fin 2) ℝ Plane)
    (hb : Orthonormal ℝ (fun i ↦ fderiv ℝ F x (b i))) (i : Fin 2) :
    ‖chartNormalHessian F x b u (b i)‖ ≤
      2 * Real.sqrt (chartSecondFundamentalSq F basis x) * ‖fderiv ℝ F x u‖ := by
  let D := fderiv ℝ F x
  let B := chartNormalHessian F x b
  let A := Real.sqrt (chartSecondFundamentalSq F basis x)
  have hEntry (j : Fin 2) : ‖B (b j) (b i)‖ ≤ A := by
    apply Real.le_sqrt_of_sq_le
    rw [chartSecondFundamentalSq_eq_sum_norm_sq_in_basis F basis b x hb]
    calc
      _ ≤ ∑ k, ‖B (b j) (b k)‖ ^ 2 :=
        Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖B (b j) (b k)‖) (Finset.mem_univ i)
      _ ≤ ∑ l, ∑ k, ‖B (b l) (b k)‖ ^ 2 :=
        Finset.single_le_sum
          (fun l _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖B (b l) (b k)‖) (Finset.mem_univ j)
  have hCoord (j : Fin 2) : ‖b.repr u j‖ ≤ ‖D u‖ := by
    have hVector : D u = ∑ k, b.repr u k • D (b k) := by
      calc
        _ = D (∑ k, b.repr u k • b k) := congrArg D (b.sum_repr u).symm
        _ = _ := by simp only [map_sum, map_smul]
    have hInner : ⟪D (b j), D u⟫_ℝ = b.repr u j := by
      rw [hVector]
      simp only [inner_sum, real_inner_smul_right, show ∀ k, ⟪D (b j), D (b k)⟫_ℝ =
        if j = k then 1 else 0 from orthonormal_iff_ite.mp hb j, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← hInner, Real.norm_eq_abs]
    simpa only [show ‖D (b j)‖ = 1 from hb.norm_eq_one j, one_mul] using
      abs_real_inner_le_norm (D (b j)) (D u)
  have hLin : B u (b i) = ∑ j, b.repr u j • B (b j) (b i) := by
    conv_lhs => rw [← b.sum_repr u]
    simp only [B, chartNormalHessian, map_sum, map_smul, sum_apply, smul_apply]
  change ‖B u (b i)‖ ≤ 2 * A * ‖D u‖
  rw [hLin]
  calc
    _ ≤ ∑ j, ‖b.repr u j • B (b j) (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 2, ‖D u‖ * A := Finset.sum_le_sum fun j _ ↦ by
      rw [norm_smul]
      exact mul_le_mul (hCoord j) (hEntry j) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Fin.sum_univ_two]; ring

/-- Along a genuine material path the differential of the tangent-plane
projector is bounded in operator norm by the curvature norm times the ambient
curve speed. The constant below uses a two-vector orthonormal frame. -/
public theorem norm_deriv_chartRangeProjection_comp_le_curvature_speed
    {F : Plane → E} {U : Set Plane} (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U)
    (hImm : ∀ x ∈ U, Injective (fderiv ℝ F x))
    {ψ : ℝ → Plane} {t : ℝ} (hψ : DifferentiableAt ℝ ψ t) (ht : ψ t ∈ U) :
    DifferentiableAt ℝ (chartRangeProjection F ∘ ψ) t ∧
      ‖deriv (chartRangeProjection F ∘ ψ) t‖ ≤
        8 * Real.sqrt (chartSecondFundamentalSq F basis (ψ t)) * ‖deriv (F ∘ ψ) t‖ := by
  obtain ⟨P, b, hP, hb⟩ := exists_positive_orthonormal_chart_basis hU hF hImm
  let W (i : Fin 2) (z : Plane) := fderiv ℝ F z (P i z)
  let L (z : Plane) := Submodule.span ℝ (range fun i ↦ W i z)
  have hDF := hF.fderiv_of_isOpen hU (m := 2) (by norm_num)
  have hDC (i : Fin 2) : DifferentiableAt ℝ (P i) (ψ t) :=
    (((hP i) (ψ t) ht).contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)
  have hDFC : DifferentiableAt ℝ (fderiv ℝ F) (ψ t) :=
    ((hDF (ψ t) ht).contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)
  have hW (i : Fin 2) : DifferentiableAt ℝ (W i) (ψ t) := hDFC.clm_apply (hDC i)
  have hLoc : ∀ᶠ s in 𝓝 t, ψ s ∈ U := hψ.continuousAt.eventually (hU.mem_nhds ht)
  have hSpan (z : Plane) (hz : z ∈ U) : L z = LinearMap.range (fderiv ℝ F z).toLinearMap := by
    have he : (fun i ↦ W i z) = fun i ↦ fderiv ℝ F z (b z i) := by
      funext i
      change fderiv ℝ F z (P i z) = _
      rw [(hb z hz).1 i]
    change Submodule.span ℝ (range fun i ↦ W i z) = _
    rw [he, span_range_basis_image_eq_range]
  have he : (chartRangeProjection F ∘ ψ) =ᶠ[𝓝 t] fun s ↦ (L (ψ s)).starProjection := by
    filter_upwards [hLoc] with s hs
    rw [comp_apply, chartRangeProjection, hSpan (ψ s) hs]
  obtain ⟨hDiff, hBound⟩ := norm_deriv_projection_le_two_sum_normal_frame_velocities
    (fun i ↦ W i ∘ ψ) t (fun i ↦ (hW i).comp t hψ)
    (hLoc.mono fun s hs ↦ (hb (ψ s) hs).2.1)
  refine ⟨hDiff.congr_of_eventuallyEq he, ?_⟩
  have hFC : DifferentiableAt ℝ F (ψ t) :=
    ((hF (ψ t) ht).contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)
  have hSpeed : deriv (F ∘ ψ) t = fderiv ℝ F (ψ t) (deriv ψ t) :=
    (hFC.hasFDerivAt.comp_hasDerivAt t hψ.hasDerivAt).deriv
  have hNormal (i : Fin 2) :
      (L (ψ t))ᗮ.starProjection (deriv (W i ∘ ψ) t) =
        chartNormalHessian F (ψ t) (b (ψ t)) (deriv ψ t) (b (ψ t) i) := by
    rw [((hW i).hasFDerivAt.comp_hasDerivAt t hψ.hasDerivAt).deriv]
    change (L (ψ t))ᗮ.starProjection
      (fderiv ℝ (fun z ↦ fderiv ℝ F z (P i z)) (ψ t) (deriv ψ t)) = _
    rw [fderiv_clm_apply hDFC (hDC i)]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      map_add, (hb (ψ t) ht).1 i]
    have hMem (v : Plane) : fderiv ℝ F (ψ t) v ∈ L (ψ t) := by
      rw [hSpan (ψ t) ht]
      exact LinearMap.mem_range_self _ v
    rw [(L (ψ t)).starProjection_orthogonal_apply_eq_zero (hMem _), zero_add]
    simp only [chartNormalHessian, L, W, (hb (ψ t) ht).1]
  have hOrtho : Orthonormal ℝ (fun i ↦ fderiv ℝ F (ψ t) (b (ψ t) i)) := by
    simpa only [← (hb (ψ t) ht).1] using (hb (ψ t) ht).2.1
  rw [he.deriv_eq]
  refine hBound.trans ?_
  change 2 * ∑ i, ‖(L (ψ t))ᗮ.starProjection (deriv (W i ∘ ψ) t)‖ ≤ _
  simp_rw [hNormal]
  calc
    _ ≤ 2 * ∑ _i : Fin 2, (2 * Real.sqrt (chartSecondFundamentalSq F basis (ψ t)) *
      ‖fderiv ℝ F (ψ t) (deriv ψ t)‖) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ norm_chartNormalHessian_apply_frame_le_two F (ψ t)
            (deriv ψ t) (b (ψ t)) hOrtho i) (by norm_num)
    _ = _ := by rw [hSpeed, Fin.sum_univ_two]; ring

/-- The endpoint operator-norm tilt is bounded by the arc-length integral of the
actual second fundamental form norm along the immersed chart path. -/
public theorem norm_sub_chartRangeProjection_le_integral_curvature_speed
    {F : Plane → E} {U : Set Plane} (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U)
    (hImm : ∀ x ∈ U, Injective (fderiv ℝ F x))
    {ψ : ℝ → Plane} {a b : ℝ} (hab : a ≤ b)
    (hψ : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 ψ t) (hMaps : MapsTo ψ (Icc a b) U) :
    ‖chartRangeProjection F (ψ b) - chartRangeProjection F (ψ a)‖ ≤
      ∫ t in a..b, 8 * Real.sqrt (chartSecondFundamentalSq F basis (ψ t)) *
        ‖deriv (F ∘ ψ) t‖ := by
  have hPt (t : ℝ) (ht : t ∈ Icc a b) :=
    norm_deriv_chartRangeProjection_comp_le_curvature_speed hU hF hImm
      ((hψ t ht).differentiableAt (by norm_num)) (hMaps ht)
  apply norm_sub_le_integral_of_norm_deriv_le_of_le (f := chartRangeProjection F ∘ ψ) hab
  · exact fun t ht ↦ (hPt t ht).1.continuousAt.continuousWithinAt
  · exact fun t ht ↦ (hPt t (Ioo_subset_Icc_self ht)).1.differentiableWithinAt
  · exact Eventually.of_forall fun t ht ↦ (hPt t (Ioo_subset_Icc_self ht)).2
  · apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    have hFt := (hF (ψ t) (hMaps ht)).contDiffAt (hU.mem_nhds (hMaps ht))
    have hLI : LinearIndependent ℝ (fun i ↦ fderiv ℝ F (ψ t) (basis i)) :=
      (Module.Basis.finTwoProd ℝ).linearIndependent.map' (fderiv ℝ F (ψ t)).toLinearMap
        (LinearMap.ker_eq_bot.mpr (hImm (ψ t) (hMaps ht)))
    have hA0 := continuousAt_chartSecondFundamentalSq (hFt.of_le (by norm_num)) basis hLI
    have hA : ContinuousAt (fun s ↦ chartSecondFundamentalSq F basis (ψ s)) t :=
      hA0.comp (hψ t ht).continuousAt
    have hComp : ContDiffAt ℝ 1 (F ∘ ψ) t := (hFt.of_le (by norm_num)).comp t (hψ t ht)
    have hD : ContinuousAt (deriv (F ∘ ψ)) t := by
      simpa only [fderiv_apply_one_eq_deriv] using
        (hComp.continuousAt_fderiv one_ne_zero).clm_apply (continuousAt_const (y := (1 : ℝ)))
    exact ((continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hA)).mul hD.norm).continuousWithinAt


/-- If the integrated curvature along the material path is small, projection
onto the initial tangent plane retains a quantitatively controlled part of
every terminal tangent direction. -/
public theorem projected_tangent_norm_lower_of_integral_curvature_speed
    {F : Plane → E} {U : Set Plane} (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U)
    (hImm : ∀ x ∈ U, Injective (fderiv ℝ F x))
    {ψ : ℝ → Plane} {a b : ℝ} (hab : a ≤ b)
    (hψ : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 ψ t) (hMaps : MapsTo ψ (Icc a b) U)
    (u : Plane) :
    let v := fderiv ℝ F (ψ b) u
    (1 - ∫ t in a..b, 8 * Real.sqrt (chartSecondFundamentalSq F basis (ψ t)) *
      ‖deriv (F ∘ ψ) t‖) * ‖v‖ ≤ ‖chartRangeProjection F (ψ a) v‖ := by
  dsimp only
  let v := fderiv ℝ F (ψ b) u
  let P := chartRangeProjection F (ψ a)
  let Q := chartRangeProjection F (ψ b)
  change _ * ‖v‖ ≤ ‖P v‖
  have hQV : Q v = v := Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ u)
  have hTilt := norm_sub_chartRangeProjection_le_integral_curvature_speed hU hF hImm hab hψ hMaps
  have hError : ‖v - P v‖ ≤ ‖Q - P‖ * ‖v‖ := by
    simpa only [_root_.sub_apply, hQV] using (Q - P).le_opNorm v
  have hTriangle : ‖v‖ ≤ ‖v - P v‖ + ‖P v‖ := by
    simpa only [sub_add_cancel] using norm_add_le (v - P v) (P v)
  have hTilt' := mul_le_mul_of_nonneg_right hTilt (norm_nonneg v)
  rw [sub_mul, one_mul]
  linarith

end LeanGeometry.Ilmanen1995
