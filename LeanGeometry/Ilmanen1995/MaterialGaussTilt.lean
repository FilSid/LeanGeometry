module

public import LeanGeometry.Ilmanen1995.MaterialCurveTangentVariation
public import LeanGeometry.Huisken1990.MaterialGradient
public import LeanGeometry.Ilmanen1995.ImmersedImageTangentCone
public import LeanGeometry.Ilmanen1995.MaterialCurvatureRadonMeasure
import LeanGeometry.Ilmanen1995.ScalarSard
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # A smooth scalar tilt of the native material Gauss map -/

namespace LeanGeometry.Ilmanen1995

open Filter Function InnerProductSpace MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

local notation "Plane" => ℝ × ℝ
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem span_image_basis_eq_range (D : Plane →L[ℝ] E)
    (b : Module.Basis (Fin 2) ℝ Plane) :
    Submodule.span ℝ (range fun i ↦ D (b i)) = LinearMap.range D.toLinearMap := by
  rw [Set.range_comp' D b]
  change Submodule.span ℝ (D.toLinearMap '' range b) = _
  rw [← Submodule.map_span, b.span_eq, Submodule.map_top]

private theorem projection_eq_orthonormal_sum {v : Fin 2 → E} (hv : Orthonormal ℝ v) :
    (Submodule.span ℝ (range v)).starProjection = ∑ i, rankOne ℝ (v i) (v i) := by
  ext z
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
  simpa only [sum_apply, rankOne_apply] using L.eq_starProjection_of_mem_orthogonal hw hperp

/-- The native tangent projector is C² on a C³ immersed chart. -/
public theorem contDiffOn_chartRangeProjection
    {F : Plane → E} {U : Set Plane} (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U)
    (hImm : ∀ x ∈ U, Injective (fderiv ℝ F x)) :
    ContDiffOn ℝ 2 (chartRangeProjection F) U := by
  obtain ⟨P, b, hP, hb⟩ := exists_positive_orthonormal_chart_basis hU hF hImm
  let W (i : Fin 2) (z : Plane) := fderiv ℝ F z (P i z)
  have hW (i) : ContDiffOn ℝ 2 (W i) U :=
    (hF.fderiv_of_isOpen hU (m := 2) (by norm_num)).clm_apply (hP i)
  let rank : E →L[ℝ] E →L[ℝ] E →L[ℝ] E := rankOne ℝ
  have hTerm (i) : ContDiffOn ℝ 2 (fun z ↦ rank (W i z) (W i z)) U := by
    have hRankGlob : ContDiff ℝ 2 (fun v : E ↦ rank v) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] E) rank
    have hRank : ContDiffOn ℝ 2 (fun z ↦ rank (W i z)) U :=
      hRankGlob.comp_contDiffOn (hW i)
    exact hRank.clm_apply (hW i)
  have hSum : ContDiffOn ℝ 2 (fun z ↦ ∑ i, rank (W i z) (W i z)) U := by
    simpa only [Fin.sum_univ_two] using (hTerm 0).add (hTerm 1)
  apply hSum.congr
  intro z hz
  have hSpan : Submodule.span ℝ (range fun i ↦ W i z) =
      LinearMap.range (fderiv ℝ F z).toLinearMap := by
    suffices he : (fun i ↦ W i z) = fun i ↦ fderiv ℝ F z (b z i) by
      rw [he, span_image_basis_eq_range]
    funext i
    change fderiv ℝ F z (P i z) = _
    rw [(hb z hz).1 i]
  have hOrtho : Orthonormal ℝ (fun i ↦ W i z) := (hb z hz).2.1
  exact (congrArg (fun L : Submodule ℝ E ↦ L.starProjection) hSpan).symm.trans
    (projection_eq_orthonormal_sum hOrtho)

/-- The full Fréchet differential of the chart projector, evaluated in a
material direction, is bounded by curvature times the induced speed. -/
public theorem norm_fderiv_chartRangeProjection_apply_le
    {F : Plane → E} {U : Set Plane} (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U)
    (hImm : ∀ x ∈ U, Injective (fderiv ℝ F x)) {x : Plane} (hx : x ∈ U) (u : Plane) :
    ‖fderiv ℝ (chartRangeProjection F) x u‖ ≤
      8 * Real.sqrt (chartSecondFundamentalSq F basis x) * ‖fderiv ℝ F x u‖ := by
  let ψ (t : ℝ) := x + t • u
  have hψ : HasDerivAt ψ u 0 := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x)
  have hx₀ : ψ 0 = x := by simp only [ψ, zero_smul, add_zero]
  have hBound := (norm_deriv_chartRangeProjection_comp_le_curvature_speed hU hF hImm
    hψ.differentiableAt (hx₀.symm ▸ hx)).2
  have hProj := (((contDiffOn_chartRangeProjection hU hF hImm x hx).contDiffAt
    (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hf := (((hF x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  rw [(hProj.comp_hasDerivAt_of_eq 0 hψ hx₀.symm).deriv,
    (hf.comp_hasDerivAt_of_eq 0 hψ hx₀.symm).deriv, hx₀] at hBound
  exact hBound

/-- Smooth tilt measured by the normal components of two fixed reference
vectors. The positive regularization keeps the score smooth even at agreement. -/
@[expose] public noncomputable def gaussTiltScore
    (e : Fin 2 → E) (δ : ℝ) (P : E →L[ℝ] E) : ℝ :=
  Real.sqrt (δ ^ 2 + ∑ i, ‖P (e i) - e i‖ ^ 2) - δ

omit [FiniteDimensional ℝ E] in
private theorem gaussTiltRadicand_pos (e : Fin 2 → E) {δ : ℝ} (hδ : 0 < δ)
    (P : E →L[ℝ] E) : 0 < δ ^ 2 + ∑ i, ‖P (e i) - e i‖ ^ 2 := by positivity

omit [FiniteDimensional ℝ E] in
/-- The score is C² on the space of bounded operators. -/
public theorem contDiff_gaussTiltScore (e : Fin 2 → E) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 2 (gaussTiltScore e δ : (E →L[ℝ] E) → ℝ) := by
  have hTerm (i : Fin 2) :
      ContDiff ℝ 2 (fun P : E →L[ℝ] E ↦ ‖P (e i) - e i‖ ^ 2) :=
    (contDiff_id.clm_apply contDiff_const |>.sub contDiff_const).norm_sq ℝ
  have hR : ContDiff ℝ 2 (fun P : E →L[ℝ] E ↦ δ ^ 2 + ∑ i, ‖P (e i) - e i‖ ^ 2) := by
    simpa only [Fin.sum_univ_two] using contDiff_const.add ((hTerm 0).add (hTerm 1))
  exact (hR.sqrt fun P ↦ (gaussTiltRadicand_pos e hδ P).ne').sub contDiff_const

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_gaussTiltScore (e : Fin 2 → E) {δ : ℝ} (hδ : 0 < δ)
    (P : E →L[ℝ] E) :
    let Z (i : Fin 2) := P (e i) - e i
    let C := Real.sqrt (δ ^ 2 + ∑ i, ‖Z i‖ ^ 2)
    HasFDerivAt (gaussTiltScore e δ)
      ((1 / (2 * C)) • ∑ i,
        (2 • innerSL ℝ (Z i)).comp (ContinuousLinearMap.apply ℝ E (e i))) P := by
  dsimp only
  have hTerm (i : Fin 2) :
      HasFDerivAt (fun Q : E →L[ℝ] E ↦ ‖Q (e i) - e i‖ ^ 2)
        ((2 • innerSL ℝ (P (e i) - e i)).comp (ContinuousLinearMap.apply ℝ E (e i))) P := by
    have hA := (ContinuousLinearMap.apply ℝ E (e i)).hasFDerivAt (x := P)
    have hB : HasFDerivAt (fun Q : E →L[ℝ] E ↦ Q (e i) - e i)
        (ContinuousLinearMap.apply ℝ E (e i)) P := hA.sub_const (e i)
    exact (hasStrictFDerivAt_norm_sq (P (e i) - e i)).hasFDerivAt.comp P hB
  have hR : HasFDerivAt (fun Q : E →L[ℝ] E ↦ δ ^ 2 + ∑ i, ‖Q (e i) - e i‖ ^ 2)
      (∑ i, (2 • innerSL ℝ (P (e i) - e i)).comp (ContinuousLinearMap.apply ℝ E (e i))) P := by
    simpa only [Fin.sum_univ_two, Pi.add_apply] using ((hTerm 0).add (hTerm 1)).const_add (δ ^ 2)
  exact (hR.sqrt (gaussTiltRadicand_pos e hδ P).ne').sub_const δ

omit [FiniteDimensional ℝ E] in
/-- The score has operator differential norm at most two for unit reference
vectors. This estimate is uniform as the regularization tends to zero. -/
public theorem abs_fderiv_gaussTiltScore_apply_le
    (e : Fin 2 → E) (he : ∀ i, ‖e i‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (P V : E →L[ℝ] E) :
    |fderiv ℝ (gaussTiltScore e δ) P V| ≤ 2 * ‖V‖ := by
  let Z (i : Fin 2) := P (e i) - e i
  let C := Real.sqrt (δ ^ 2 + ∑ i, ‖Z i‖ ^ 2)
  have hC : 0 < C := Real.sqrt_pos.2 (gaussTiltRadicand_pos e hδ P)
  have hZ (i : Fin 2) : ‖Z i‖ ≤ C := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsum : ‖Z i‖ ^ 2 ≤ ∑ j, ‖Z j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖Z j‖) (Finset.mem_univ i)
    linarith only [hsum, sq_nonneg δ]
  have hc (i : Fin 2) : |⟪Z i, V (e i)⟫_ℝ| ≤ C * ‖V‖ := by
    have hVi : ‖V (e i)‖ ≤ ‖V‖ := by simpa only [he i, mul_one] using V.le_opNorm (e i)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hZ i) hVi (norm_nonneg _) hC.le)
  rw [(hasFDerivAt_gaussTiltScore e hδ P).fderiv]
  change |((1 / (2 * C)) • ∑ i, (2 • innerSL ℝ (Z i)).comp
    (ContinuousLinearMap.apply ℝ E (e i))) V| ≤ _
  simp only [Fin.sum_univ_two, smul_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hAlg : (1 / (2 * C)) * (2 * ⟪Z 0, V (e 0)⟫_ℝ + 2 * ⟪Z 1, V (e 1)⟫_ℝ) =
      (⟪Z 0, V (e 0)⟫_ℝ + ⟪Z 1, V (e 1)⟫_ℝ) / C := by
    field_simp
  rw [hAlg, abs_div, abs_of_pos hC, div_le_iff₀ hC]
  exact (abs_add_le ..).trans (by linarith only [hc 0, hc 1])

/-- The ambient realization of the induced material gradient has norm bounded
by the actual second fundamental form norm, uniformly in regularization. -/
public theorem norm_chartGradient_gaussTiltScore_le
    {F : Plane → E} {U : Set Plane} (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U)
    (hImm : ∀ x ∈ U, Injective (fderiv ℝ F x))
    (e : Fin 2 → E) (he : ∀ i, ‖e i‖ = 1) {δ : ℝ} (hδ : 0 < δ) {x : Plane} (hx : x ∈ U) :
    ‖Huisken1990.chartGradient F basis (gaussTiltScore e δ ∘ chartRangeProjection F) x‖ ≤
      16 * Real.sqrt (chartSecondFundamentalSq F basis x) := by
  let f := gaussTiltScore e δ ∘ chartRangeProjection F
  let g := Huisken1990.chartGradient F basis f x
  let A := Real.sqrt (chartSecondFundamentalSq F basis x)
  obtain ⟨⟨u, hu⟩, hPair⟩ := Huisken1990.chartGradient_spec_basis basis F f x (hImm x hx)
  change fderiv ℝ F x u = g at hu
  have hProj := (((contDiffOn_chartRangeProjection hU hF hImm x hx).contDiffAt
    (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hScore := (contDiff_gaussTiltScore e hδ).differentiable (by norm_num)
  have hChain := ((hScore _).hasFDerivAt.comp x hProj).fderiv
  have hBound : |fderiv ℝ f x u| ≤ 16 * A * ‖g‖ := by
    rw [hChain, ContinuousLinearMap.comp_apply]
    calc
      _ ≤ 2 * ‖fderiv ℝ (chartRangeProjection F) x u‖ :=
        abs_fderiv_gaussTiltScore_apply_le e he hδ _ _
      _ ≤ 2 * (8 * A * ‖fderiv ℝ F x u‖) :=
        mul_le_mul_of_nonneg_left (norm_fderiv_chartRangeProjection_apply_le hU hF hImm hx u) (by norm_num)
      _ = _ := by rw [hu]; ring
  rw [← hPair u, hu, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hBound
  change ‖g‖ ≤ 16 * A
  by_contra! h
  have hg : 0 < ‖g‖ := lt_of_le_of_lt (by positivity) h
  exact (not_lt_of_ge hBound) (by
    convert mul_lt_mul_of_pos_right h hg using 1
    ring)

/-- Almost every scalar tilt level is regular in the chart, so it can serve as
a genuine smooth cut level. -/
public theorem ae_regular_gaussTiltScore_chart
    {F : Plane → E} {U : Set Plane} (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U)
    (hImm : ∀ x ∈ U, Injective (fderiv ℝ F x))
    (e : Fin 2 → E) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ r : ℝ ∂volume, ∀ x ∈ U, (gaussTiltScore e δ ∘ chartRangeProjection F) x = r →
      fderiv ℝ (gaussTiltScore e δ ∘ chartRangeProjection F) x ≠ 0 := by
  let f := gaussTiltScore e δ ∘ chartRangeProjection F
  have hf := (contDiff_gaussTiltScore e hδ).comp_contDiffOn
    (contDiffOn_chartRangeProjection hU hF hImm)
  have hNull := volume_image_critical_points_eq_zero_of_contDiffOn hU hf
  have hAE : ∀ᵐ r : ℝ ∂volume, r ∉ f '' {x ∈ U | fderiv ℝ f x = 0} :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hNull)
  filter_upwards [hAE] with r hr x hx hxr hCrit
  exact hr ⟨x, ⟨hx, hCrit⟩, hxr⟩



omit [FiniteDimensional ℝ E] in
/-- A nonnegative level of the regularized score is exactly a level of the
squared normal departure of the two reference directions. -/
public theorem gaussTiltScore_eq_iff (e : Fin 2 → E) {δ r : ℝ}
    (hδ : 0 < δ) (hr : 0 ≤ r) (P : E →L[ℝ] E) :
    gaussTiltScore e δ P = r ↔
      (∑ i, ‖P (e i) - e i‖ ^ 2) = r ^ 2 + 2 * δ * r := by
  let A := ∑ i, ‖P (e i) - e i‖ ^ 2
  change Real.sqrt (δ ^ 2 + A) - δ = r ↔ A = r ^ 2 + 2 * δ * r
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  constructor
  · intro h
    have hs := Real.sq_sqrt (show 0 ≤ δ ^ 2 + A by positivity)
    have he : Real.sqrt (δ ^ 2 + A) = r + δ := by linarith only [h]
    rw [he] at hs
    nlinarith only [hs]
  · intro h
    have hs : δ ^ 2 + A = (r + δ) ^ 2 := by nlinarith only [h]
    rw [hs, Real.sqrt_sq (by positivity)]
    ring

omit [FiniteDimensional ℝ E] in
/-- A zero score means exactly that the reference directions are fixed by
the tested operator. -/
public theorem gaussTiltScore_eq_zero_iff (e : Fin 2 → E) {δ : ℝ}
    (hδ : 0 < δ) (P : E →L[ℝ] E) :
    gaussTiltScore e δ P = 0 ↔ ∀ i, P (e i) = e i := by
  rw [gaussTiltScore_eq_iff e hδ le_rfl P]
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖P (e i) - e i‖),
    Finset.mem_univ, true_implies, pow_eq_zero_iff (by decide : 2 ≠ 0),
    norm_eq_zero, sub_eq_zero]

/-- At a given score level all reference-tangent unit directions have
normal error at most twice the raw score norm. -/
public theorem norm_sub_apply_le_of_gaussTiltScore_eq
    {e : Fin 2 → E} (he : Orthonormal ℝ e) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r)
    (P : E →L[ℝ] E) (hScore : gaussTiltScore e δ P = r)
    {v : E} (hv : v ∈ Submodule.span ℝ (range e)) :
    ‖P v - v‖ ≤ 2 * Real.sqrt (r ^ 2 + 2 * δ * r) * ‖v‖ := by
  let R := Real.sqrt (r ^ 2 + 2 * δ * r)
  have hTerms (i : Fin 2) : ‖P (e i) - e i‖ ≤ R := by
    apply Real.le_sqrt_of_sq_le
    rw [← (gaussTiltScore_eq_iff e hδ hr P).mp hScore]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖P (e j) - e j‖) (Finset.mem_univ i)
  have hExpand : v = ∑ i, ⟪e i, v⟫_ℝ • e i := by
    have hSelf := (Submodule.starProjection_eq_self_iff.mpr hv).symm
    rw [projection_eq_orthonormal_sum he] at hSelf
    simpa only [sum_apply, rankOne_apply] using hSelf
  let Q := P - ContinuousLinearMap.id ℝ E
  change ‖Q v‖ ≤ 2 * R * ‖v‖
  have hEach (i : Fin 2) : ‖Q (⟪e i, v⟫_ℝ • e i)‖ ≤ R * ‖v‖ := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    have hi := abs_real_inner_le_norm (e i) v
    rw [he.norm_eq_one i, one_mul] at hi
    exact mul_le_mul (hTerms i) hi (abs_nonneg _) (by positivity)
  calc
    _ = ‖∑ i, Q (⟪e i, v⟫_ℝ • e i)‖ := by
      rw [← map_sum, ← hExpand]
    _ ≤ ∑ i, ‖Q (⟪e i, v⟫_ℝ • e i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 2, R * ‖v‖ := Finset.sum_le_sum fun i _ ↦ hEach i
    _ = _ := by simp only [Fin.sum_univ_two]; ring

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]

/-- The tilt score of the actual material tangent plane. -/
@[expose] public noncomputable def gaussTilt (S : ProperImmersedSurfaceSlice M E)
    (e : Fin 2 → E) (δ : ℝ) (x : M) : ℝ :=
  gaussTiltScore e δ (S.tangentPlane x).val

/-- The globally defined material tilt has the chartwise projector description. -/
public theorem gaussTilt_comp_inverse_eqOn (S : ProperImmersedSurfaceSlice M E)
    (e : Fin 2 → E) (δ : ℝ) (i : ℕ) :
    EqOn (S.gaussTilt e δ ∘ S.inverse i)
      (gaussTiltScore e δ ∘ chartRangeProjection (S.position ∘ S.inverse i)) (S.charts i).target := by
  intro z hz
  let x := S.inverse i z
  have hx : x ∈ (S.charts i).source := by
    dsimp only [x]
    rw [S.inverse_eq i hz]
    exact (S.charts i).map_target hz
  have hxz : S.charts i x = z := by
    dsimp only [x]
    rw [S.inverse_eq i hz, (S.charts i).right_inv hz]
  change gaussTiltScore e δ (S.tangentPlane x).val =
    gaussTiltScore e δ (chartRangeProjection (S.position ∘ S.inverse i) z)
  rw [S.tangentPlane_val_eq_chart_range_starProjection hx, hxz, chartRangeProjection]

omit [FiniteDimensional ℝ E] in
private theorem injective_material_chart_derivative (S : ProperImmersedSurfaceSlice M E)
    (i : ℕ) (z : Plane) (hz : z ∈ (S.charts i).target) :
    Injective (fderiv ℝ (S.position ∘ S.inverse i) z) := by
  have hBasis : (![(1, 0), (0, 1)] : Fin 2 → Plane) = ⇑(Module.Basis.finTwoProd ℝ) := by
    funext j
    fin_cases j <;> simp
  exact LinearMap.injective_of_linearIndependent (f := (fderiv ℝ (S.position ∘ S.inverse i) z).toLinearMap)
    (by rw [hBasis, (Module.Basis.finTwoProd ℝ).span_eq]) (S.frameIndependent i z hz)

/-- The native material tilt is C² in each C³ immersion chart. -/
public theorem contDiffOn_gaussTilt_comp_inverse (S : ProperImmersedSurfaceSlice M E)
    (e : Fin 2 → E) {δ : ℝ} (hδ : 0 < δ) (i : ℕ)
    (hC3 : ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target) :
    ContDiffOn ℝ 2 (S.gaussTilt e δ ∘ S.inverse i) (S.charts i).target :=
  ((contDiff_gaussTiltScore e hδ).comp_contDiffOn
    (contDiffOn_chartRangeProjection (S.charts i).open_target hC3
      (injective_material_chart_derivative S i))).congr (S.gaussTilt_comp_inverse_eqOn e δ i)

/-- In every chart the global score has induced gradient no larger than the
stated multiple of the global material curvature norm. -/
public theorem norm_chartGradient_gaussTilt_le (S : ProperImmersedSurfaceSlice M E)
    (e : Fin 2 → E) (he : ∀ i, ‖e i‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    {i : ℕ} {x : M} (hx : x ∈ (S.charts i).source)
    (hC3 : ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target) :
    ‖Huisken1990.chartGradient (S.position ∘ S.inverse i) basis
      (S.gaussTilt e δ ∘ S.inverse i) (S.charts i x)‖ ≤ 16 * Real.sqrt (S.secondFundamentalSq x) := by
  have hz := (S.charts i).map_source hx
  have hEq := (S.gaussTilt_comp_inverse_eqOn e δ i).eventuallyEq_of_mem
    ((S.charts i).open_target.mem_nhds hz)
  simp only [Huisken1990.chartGradient, hEq.fderiv_eq (𝕜 := ℝ), S.secondFundamentalSq_eq_chart hx]
  exact norm_chartGradient_gaussTiltScore_le (S.charts i).open_target hC3
    (injective_material_chart_derivative S i) e he hδ hz

/-- Almost every value is regular in every chart of the actual material
surface. The same threshold works simultaneously on all material sheets. -/
public theorem ae_regular_gaussTilt (S : ProperImmersedSurfaceSlice M E)
    (e : Fin 2 → E) {δ : ℝ} (hδ : 0 < δ)
    (hC3 : ∀ i, ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target) :
    ∀ᵐ r : ℝ ∂volume, ∀ i x, x ∈ (S.charts i).source → S.gaussTilt e δ x = r →
      fderiv ℝ (S.gaussTilt e δ ∘ S.inverse i) (S.charts i x) ≠ 0 := by
  have hEach (i : ℕ) := ae_regular_gaussTiltScore_chart (S.charts i).open_target (hC3 i)
    (injective_material_chart_derivative S i) e hδ
  filter_upwards [ae_all_iff.mpr hEach] with r hr i x hx hxr
  let z := S.charts i x
  have hz : z ∈ (S.charts i).target := (S.charts i).map_source hx
  have hInv : S.inverse i z = x := (S.inverse_eq i hz).trans ((S.charts i).left_inv hx)
  have hEq := (S.gaussTilt_comp_inverse_eqOn e δ i).eventuallyEq_of_mem
    ((S.charts i).open_target.mem_nhds hz)
  rw [hEq.fderiv_eq (𝕜 := ℝ)]
  apply hr i z hz
  rw [← S.gaussTilt_comp_inverse_eqOn e δ i hz, Function.comp_apply, hInv]
  exact hxr

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
