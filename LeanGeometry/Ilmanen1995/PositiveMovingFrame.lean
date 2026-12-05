module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Separation.Regular
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! # A positive moving frame on an immersion chart

Apply Gram–Schmidt to the coordinate tangent vectors and retain their
preimages in chart coordinates. The triangular change of basis has
positive diagonal, so the frame carries the given chart orientation.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff InnerProductSpace Topology

local notation "Plane" => ℝ × ℝ
local notation "axis₀" => ((1,0) : Plane)
local notation "axis₁" => ((0,1) : Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def chartFrameProjectionCoeff (F : Plane → E) (x : Plane) : ℝ :=
  ⟪fderiv ℝ F x axis₀, fderiv ℝ F x axis₁⟫_ℝ / ‖fderiv ℝ F x axis₀‖ ^ 2

private noncomputable def chartFrameComplement (F : Plane → E) (x : Plane) : Plane :=
  axis₁ - chartFrameProjectionCoeff F x • axis₀

/-- The normalized coordinate axes after Gram–Schmidt for the induced
metric. The ambient images under the derivative are the orthonormal vectors. -/
public noncomputable def chartGramSchmidtFrame
    (F : Plane → E) (i : Fin 2) (x : Plane) : Plane :=
  ![‖fderiv ℝ F x axis₀‖⁻¹ • axis₀,
    ‖fderiv ℝ F x (chartFrameComplement F x)‖⁻¹ • chartFrameComplement F x] i

private theorem chartFrameComplement_second (F : Plane → E) (x : Plane) :
    (chartFrameComplement F x).2 = 1 := by
  simp [chartFrameComplement]

private theorem chartFrame_axis_image_ne_zero {F : Plane → E} {x : Plane}
    (h : Injective (fderiv ℝ F x)) : fderiv ℝ F x axis₀ ≠ 0 := by
  intro hz
  have h0 : axis₀ = (0 : Plane) := h (hz.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst h0)

private theorem chartFrame_complement_image_ne_zero {F : Plane → E} {x : Plane}
    (h : Injective (fderiv ℝ F x)) : fderiv ℝ F x (chartFrameComplement F x) ≠ 0 := by
  intro hz
  have h0 : chartFrameComplement F x = 0 := h (hz.trans (map_zero _).symm)
  exact one_ne_zero ((chartFrameComplement_second F x).symm.trans (congrArg Prod.snd h0))

/-- The frame's coordinate vector fields are C² on an open C³ immersion
chart. -/
public theorem contDiffOn_chartGramSchmidtFrame {F : Plane → E} {U : Set Plane}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U)
    (hImm : ∀ x ∈ U, Injective (fderiv ℝ F x)) (i : Fin 2) :
    ContDiffOn ℝ 2 (chartGramSchmidtFrame F i) U := by
  have hD := hF.fderiv_of_isOpen hU (m := 2) (by norm_num)
  have h₀ : ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ F x axis₀) U :=
    hD.clm_apply contDiffOn_const
  have h₁ : ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ F x axis₁) U :=
    hD.clm_apply contDiffOn_const
  have hNZ (x : Plane) (hx : x ∈ U) := chartFrame_axis_image_ne_zero (hImm x hx)
  have hCQ : ContDiffOn ℝ 2 (chartFrameProjectionCoeff F) U :=
    (h₀.inner ℝ h₁).div (h₀.norm_sq ℝ) (fun x hx ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hNZ x hx)))
  have hQ : ContDiffOn ℝ 2 (chartFrameComplement F) U :=
    contDiffOn_const.sub (hCQ.smul contDiffOn_const)
  have hDq : ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ F x (chartFrameComplement F x)) U :=
    hD.clm_apply hQ
  have hqNZ (x : Plane) (hx : x ∈ U) := chartFrame_complement_image_ne_zero (hImm x hx)
  fin_cases i
  · change ContDiffOn ℝ 2 (fun x ↦ ‖fderiv ℝ F x axis₀‖⁻¹ • axis₀) U
    exact ((h₀.norm ℝ hNZ).inv (fun x hx ↦ norm_ne_zero_iff.mpr (hNZ x hx))).smul contDiffOn_const
  · change ContDiffOn ℝ 2 (fun x ↦ ‖fderiv ℝ F x (chartFrameComplement F x)‖⁻¹ •
      chartFrameComplement F x) U
    exact ((hDq.norm ℝ hqNZ).inv (fun x hx ↦ norm_ne_zero_iff.mpr (hqNZ x hx))).smul hQ

/-- The coordinate fields push forward to an orthonormal ambient frame. -/
public theorem orthonormal_chartGramSchmidtFrame {F : Plane → E} {x : Plane}
    (hImm : Injective (fderiv ℝ F x)) :
    Orthonormal ℝ (fun i ↦ fderiv ℝ F x (chartGramSchmidtFrame F i x)) := by
  let A := fderiv ℝ F x axis₀
  let Q := fderiv ℝ F x (chartFrameComplement F x)
  have hA : A ≠ 0 := chartFrame_axis_image_ne_zero hImm
  have hQ : Q ≠ 0 := chartFrame_complement_image_ne_zero hImm
  have hAQ : ⟪A, Q⟫_ℝ = 0 := by
    rw [show Q = fderiv ℝ F x axis₁ - chartFrameProjectionCoeff F x • A by
      simp only [Q, chartFrameComplement, map_sub, map_smul, A]]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    change ⟪A, fderiv ℝ F x axis₁⟫_ℝ - (⟪A, fderiv ℝ F x axis₁⟫_ℝ / ‖A‖ ^ 2) * ‖A‖ ^ 2 = 0
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hA)), sub_self]
  have hn (v : E) (hv : v ≠ 0) : ⟪‖v‖⁻¹ • v, ‖v‖⁻¹ • v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_pow]
  have hvec : (fun i ↦ fderiv ℝ F x (chartGramSchmidtFrame F i x)) = ![‖A‖⁻¹ • A, ‖Q‖⁻¹ • Q] := by
    funext i
    fin_cases i
    · change fderiv ℝ F x (‖A‖⁻¹ • axis₀) = ‖A‖⁻¹ • A
      exact map_smul (fderiv ℝ F x) _ _
    · change fderiv ℝ F x (‖Q‖⁻¹ • chartFrameComplement F x) = ‖Q‖⁻¹ • Q
      exact map_smul (fderiv ℝ F x) _ _
  have h₀₁ : ⟪‖A‖⁻¹ • A, ‖Q‖⁻¹ • Q⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hAQ, mul_zero, mul_zero]
  have h₁₀ : ⟪‖Q‖⁻¹ • Q, ‖A‖⁻¹ • A⟫_ℝ = 0 := (real_inner_comm _ _).trans h₀₁
  rw [hvec, orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · exact hn A hA
  · exact h₀₁
  · exact h₁₀
  · exact hn Q hQ

/-- The determinant of the moving frame in standard coordinates is
positive. Both diagonal entries are the reciprocals of nonzero speeds. -/
public theorem det_chartGramSchmidtFrame_pos {F : Plane → E} {x : Plane}
    (hImm : Injective (fderiv ℝ F x)) :
    0 < (Module.Basis.finTwoProd ℝ).det (fun i ↦ chartGramSchmidtFrame F i x) := by
  let A := fderiv ℝ F x axis₀
  let Q := fderiv ℝ F x (chartFrameComplement F x)
  have hA : 0 < ‖A‖ := norm_pos_iff.mpr (chartFrame_axis_image_ne_zero hImm)
  have hQ : 0 < ‖Q‖ := norm_pos_iff.mpr (chartFrame_complement_image_ne_zero hImm)
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simpa [Module.Basis.toMatrix_apply, Module.Basis.coe_finTwoProd_repr, chartGramSchmidtFrame,
    chartFrameComplement_second, A, Q] using mul_pos (inv_pos.mpr hA) (inv_pos.mpr hQ)

/-- A C³ immersed chart admits C² frame fields and a pointwise basis.
Orthonormality and the orientation hold on the open chart. The basis
determinant of the standard coordinate frame is positive in this order. -/
public theorem exists_positive_orthonormal_chart_basis {F : Plane → E} {U : Set Plane}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U)
    (hImm : ∀ x ∈ U, Injective (fderiv ℝ F x)) :
    ∃ (P : Fin 2 → Plane → Plane) (b : Plane → Module.Basis (Fin 2) ℝ Plane),
      (∀ i, ContDiffOn ℝ 2 (P i) U) ∧ ∀ x ∈ U,
        (∀ i, P i x = b x i) ∧ Orthonormal ℝ (fun i ↦ fderiv ℝ F x (P i x)) ∧
        0 < (b x).det (Module.Basis.finTwoProd ℝ) := by
  classical
  let P := chartGramSchmidtFrame F
  have hOrtho (x : Plane) (hx : x ∈ U) := orthonormal_chartGramSchmidtFrame (hImm x hx)
  have hLI (x : Plane) (hx : x ∈ U) : LinearIndependent ℝ (fun i ↦ P i x) :=
    (hOrtho x hx).linearIndependent.of_comp (fderiv ℝ F x).toLinearMap
  have hDim : Fintype.card (Fin 2) = Module.finrank ℝ Plane := by
    simp [Module.finrank_prod]
  let b (x : Plane) : Module.Basis (Fin 2) ℝ Plane :=
    if hx : x ∈ U then basisOfLinearIndependentOfCardEqFinrank (hLI x hx) hDim
    else Module.Basis.finTwoProd ℝ
  have hEq (x : Plane) (hx : x ∈ U) : (b x : Fin 2 → Plane) = fun i ↦ P i x := by
    simp [b, hx, coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨P, b, contDiffOn_chartGramSchmidtFrame hU hF hImm, ?_⟩
  intro x hx
  refine ⟨fun i ↦ (congrFun (hEq x hx) i).symm, hOrtho x hx, ?_⟩
  let std := Module.Basis.finTwoProd ℝ
  have hpos : 0 < std.det (b x) := hEq x hx ▸ det_chartGramSchmidtFrame_pos (hImm x hx)
  have hOne : std.det (b x) * (b x).det std = 1 := by rw [std.det_mul_det, std.det_self]
  exact pos_of_mul_pos_right (hOne ▸ zero_lt_one) hpos.le

private theorem contDiff_smul_of_chart_support {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set Plane} (hU : IsOpen U)
    {n : WithTop ℕ∞} {χ : Plane → ℝ} (hχ : ContDiff ℝ n χ) (hSupp : tsupport χ ⊆ U)
    {G : Plane → X} (hG : ContDiffOn ℝ n G U) :
    ContDiff ℝ n (fun x ↦ χ x • G x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul ((hG x hx).contDiffAt (hU.mem_nhds hx))
  · have hzero := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport χ from fun h ↦ hx (hSupp h))
    apply (contDiffAt_const (c := (0 : X))).congr_of_eventuallyEq
    filter_upwards [hzero] with y hy
    rw [show χ y = 0 from hy, zero_smul]

/-- Near a compact part of an immersion chart, the map and its positive
moving frame can be realized by globally C³ and C² functions. Their
cutoffs are identically one on an open neighborhood of the compact set. -/
public theorem exists_global_extension_positive_chart_basis
    {F : Plane → E} {U K : Set Plane} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hF : ContDiffOn ℝ 3 F U) (hImm : ∀ x ∈ U, Injective (fderiv ℝ F x)) :
    ∃ (G : Plane → E) (P : Fin 2 → Plane → Plane) (b : Plane → Module.Basis (Fin 2) ℝ Plane)
      (V : Set Plane), ContDiff ℝ 3 G ∧ (∀ i, ContDiff ℝ 2 (P i)) ∧
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ EqOn G F V ∧ ∀ x ∈ V,
        (∀ i, P i x = b x i) ∧ Orthonormal ℝ (fun i ↦ fderiv ℝ G x (P i x)) ∧
        0 < (b x).det (Module.Basis.finTwoProd ℝ) := by
  obtain ⟨P, b, hP, hFrame⟩ := exists_positive_orthonormal_chart_basis hU hF hImm
  obtain ⟨V, hV, hKV, hVclU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨W, hW, hVW, hWU, _⟩ := exists_open_between_and_isCompact_closure hVc hU hVclU
  obtain ⟨χ, hχ, _, hχSupp, hχOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 3) hW isClosed_closure hVW
  have hSupp : tsupport χ ⊆ U := by rwa [tsupport, hχSupp]
  have hVU : V ⊆ U := subset_closure.trans hVclU
  let G (x : Plane) := χ x • F x
  let Q (i : Fin 2) (x : Plane) := χ x • P i x
  have hOne (x : Plane) (hx : x ∈ V) : χ x = 1 := (hχOne x).mp (subset_closure hx)
  have hEq : EqOn G F V := fun x hx ↦ by simp only [G, hOne x hx, one_smul]
  have hQsmooth (i : Fin 2) : ContDiff ℝ 2 (Q i) :=
    contDiff_smul_of_chart_support (n := 2) (G := P i) hU (hχ.of_le (by decide)) hSupp (hP i)
  refine ⟨G, Q, b, V, contDiff_smul_of_chart_support hU hχ hSupp hF, hQsmooth,
    hV, hKV, hVU, hEq, ?_⟩
  intro x hx
  have hLocal : G =ᶠ[𝓝 x] F := (hV.eventually_mem hx).mono fun _ hy ↦ hEq hy
  have hD : fderiv ℝ G x = fderiv ℝ F x := hLocal.fderiv_eq
  obtain ⟨hPx, hOx, hPos⟩ := hFrame x (hVU hx)
  have hQ (i : Fin 2) : Q i x = P i x := by simp only [Q, hOne x hx, one_smul]
  exact ⟨fun i ↦ (hQ i).trans (hPx i), by simpa only [hQ, hD] using hOx, hPos⟩

end LeanGeometry.Ilmanen1995
