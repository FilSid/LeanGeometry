module

public import LeanGeometry.Huisken1990.InducedMeasure

/-! # Tangent gradients in overlapping material charts

The induced gradient is the unique vector in the tangent image pairing with
each tangent vector to give the directional derivative of the scalar field.
-/

namespace LeanGeometry.Huisken1990
open Function Set Filter Topology
open scoped InnerProductSpace ContDiff

noncomputable section
variable {n m : ℕ} {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace P]
local notation "X" => Fin n → ℝ
local notation "e" => fun i : Fin n ↦ Pi.single i (1 : ℝ)

private theorem chartGradient_spec (F : X → E) (f : X → ℝ) (x : X)
    (hi : Injective (fderiv ℝ F x)) :
    chartGradient F e f x ∈ LinearMap.range (fderiv ℝ F x).toLinearMap ∧
    ∀ w, ⟪chartGradient F e f x, fderiv ℝ F x w⟫_ℝ = fderiv ℝ f x w := by
  let v (i : Fin n) := fderiv ℝ F x (Pi.single i 1)
  have hv : LinearIndependent ℝ v := by
    simpa [v, Function.comp_def, Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin n)).linearIndependent.map'
      (fderiv ℝ F x).toLinearMap (LinearMap.ker_eq_bot.mpr hi)
  have hdual (i j : Fin n) : ⟪dualTangent v i, v j⟫_ℝ = if i = j then 1 else 0 := by
    have hdet := (Matrix.posDef_gram_of_linearIndependent hv).det_pos
    have hm := congrFun (congrFun ((Matrix.gram ℝ v).nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet.ne')) i) j
    simpa [dualTangent, sum_inner, real_inner_smul_left, Matrix.mul_apply, Matrix.one_apply] using hm
  constructor
  · apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ ⟨_,rfl⟩
  · intro w
    have hlin (i : Fin n) : ⟪chartGradient F e f x, v i⟫_ℝ = fderiv ℝ f x (Pi.single i 1) := by
      change ⟪∑ j, _ • dualTangent v j, v i⟫_ℝ = _
      simp [sum_inner, real_inner_smul_left, hdual]
    nth_rw 1 2 [pi_eq_sum_univ' w]
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (w i * ·) (hlin i)

namespace MaterialCoordinates
variable (C : MaterialCoordinates m n P)

private theorem deriv_transition (f : P → E) (h : ∀ i, Differentiable ℝ (f ∘ C.chart i))
    (i j : Fin m) {x : X} (hx : C.chart i x ∈ range (C.chart j)) :
    fderiv ℝ (f ∘ C.chart i) x =
      (fderiv ℝ (f ∘ C.chart j) (C.transition i j x)).comp (fderiv ℝ (C.transition i j) x) := by
  have he : f ∘ C.chart i =ᶠ[𝓝 x] (f ∘ C.chart j) ∘ C.transition i j :=
    ((C.overlap_open i j).eventually_mem hx).mono fun y hy => congrArg f (C.coordinate i j y hy).symm
  exact (he.fderiv_eq (𝕜 := ℝ)).trans (fderiv_comp _ (h j _) (C.differentiable i j x hx))

private theorem gradient_eq (F : P → E) (f : P → ℝ)
    (hF : ∀ i, Differentiable ℝ (F ∘ C.chart i)) (hf : ∀ i, Differentiable ℝ (f ∘ C.chart i))
    (hi : ∀ i x, Injective (fderiv ℝ (F ∘ C.chart i) x))
    (i j : Fin m) (x y : X) (hxy : C.chart i x = C.chart j y) :
    chartGradient (F ∘ C.chart i) e (f ∘ C.chart i) x =
      chartGradient (F ∘ C.chart j) e (f ∘ C.chart j) y := by
  have hx : C.chart i x ∈ range (C.chart j) := ⟨y,hxy.symm⟩
  have hy : C.chart j y ∈ range (C.chart i) := ⟨x,hxy⟩
  have hij := (C.embedding j).injective ((C.coordinate i j x hx).trans hxy)
  have hji := (C.embedding i).injective ((C.coordinate j i y hy).trans hxy.symm)
  have hFi := C.deriv_transition F hF i j hx
  have hFj := C.deriv_transition F hF j i hy
  have hj := C.deriv_transition f hf j i hy
  rw [hij] at hFi
  rw [hji] at hFj hj
  let v := chartGradient (F ∘ C.chart i) e (f ∘ C.chart i) x
  let w := chartGradient (F ∘ C.chart j) e (f ∘ C.chart j) y
  obtain ⟨⟨z,hz⟩, hv⟩ := chartGradient_spec _ (f ∘ C.chart i) _ (hi i x)
  obtain ⟨⟨z',hz'⟩, hw⟩ := chartGradient_spec _ (f ∘ C.chart j) _ (hi j y)
  change v = w
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ (F ∘ C.chart j) y u = v - w := by
    refine ⟨fderiv ℝ (C.transition i j) x z - z', ?_⟩
    rw [map_sub]
    exact congrArg₂ (· - ·) ((DFunLike.congr_fun hFi z).symm.trans hz) hz'
  conv => lhs; arg 2; rw [← hu]
  rw [real_inner_comm, inner_sub_left]
  change ⟪v, fderiv ℝ (F ∘ C.chart j) y u⟫_ℝ - ⟪chartGradient _ _ _ _, _⟫_ℝ = 0
  rw [hw u, hj, hFj]
  exact sub_eq_zero.mpr (hv _)

/-- Gradient in ambient coordinates of a material scalar function. -/
@[expose] public def gradient (F : P → E) (f : P → ℝ) (p : P) : E :=
  chartGradient (F ∘ C.chart (C.cover p).choose) e (f ∘ C.chart (C.cover p).choose)
    (C.cover p).choose_spec.choose

public theorem gradient_chart (F : P → E) (f : P → ℝ)
    (hF : ∀ i, Differentiable ℝ (F ∘ C.chart i)) (hf : ∀ i, Differentiable ℝ (f ∘ C.chart i))
    (hi : ∀ i x, Injective (fderiv ℝ (F ∘ C.chart i) x)) (i : Fin m) (x : X) :
    C.gradient F f (C.chart i x) = chartGradient (F ∘ C.chart i) e (f ∘ C.chart i) x :=
  C.gradient_eq F f hF hf hi _ _ _ _ (C.cover (C.chart i x)).choose_spec.choose_spec

end MaterialCoordinates
end
end LeanGeometry.Huisken1990
