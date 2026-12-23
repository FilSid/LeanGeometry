import LeanGeometry.GMT.Varifold.FirstVariation

open LeanGeometry.GMT.Varifold MeasureTheory Set
open scoped InnerProductSpace ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {m : ℕ} {V : Measure (E × OpenGA.Grassmannian E m)}
  {U : Set E} {H ν X : E → E} {σ : Measure E}

-- The constant works for every support in W and all norm bounds, zero included.
example (hb : HasLocallyBoundedFirstVariationOn U V) {W : Set E}
    (hc : IsCompact (closure W)) (hU : closure W ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y →
      tsupport Y ⊆ W → ∀ M : ℝ, 0 ≤ M → (∀ x, ‖Y x‖ ≤ M) →
        |firstVariation V Y| ≤ C * M := by
  obtain ⟨C, hC, h⟩ := hb.2 _ hc hU
  refine ⟨C, hC, fun Y hY hcomp hs M hM hbound ↦ ?_⟩
  have hscale (a : ℝ) : firstVariation V (a • Y) = a * firstVariation V Y := by
    have hdiv : tangentialDivergence (m := m) (a • Y) =
        (fun p ↦ a • tangentialDivergence (m := m) Y p) := by
      funext p
      rw [tangentialDivergence, fderiv_const_smul (hY.differentiable one_ne_zero _),
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.toLinearMap_smul, map_smul]
      rfl
    unfold firstVariation
    rw [hdiv, integral_smul, smul_eq_mul]
  rcases hM.eq_or_lt with hM | hM
  · subst M
    have hz : Y = (0 : E → E) := funext fun x ↦ norm_le_zero_iff.mp (hbound x)
    have hzero := hscale 0
    rw [zero_smul, zero_mul] at hzero
    rw [hz, hzero, abs_zero, mul_zero]
  have hs' : tsupport (M⁻¹ • Y) ⊆ tsupport Y := tsupport_smul_subset_right (fun _ ↦ M⁻¹) Y
  have ht : IsTestFieldOn (closure W) (M⁻¹ • Y) :=
    ⟨hY.const_smul _, IsCompact.of_isClosed_subset hcomp (isClosed_tsupport _) hs',
      hs'.trans (hs.trans subset_closure)⟩
  have hu : ∀ x, ‖(M⁻¹ • Y) x‖ ≤ 1 := by
    intro x
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM),
      inv_mul_le_iff₀ hM, mul_one]
    exact hbound x
  have hnorm := h _ ht hu
  rwa [hscale, abs_mul, abs_of_pos (inv_pos.mpr hM), inv_mul_le_iff₀ hM, mul_comm M] at hnorm

-- The sign and the nonzero singular action can be recovered independently.
example [BorelSpace E] (h : HasFirstVariationDecompositionOn U V H σ ν)
    (hX : IsTestFieldOn U X) :
    Integrable (fun p ↦ LinearMap.trace ℝ E (p.2.projection.comp
      (fderiv ℝ X p.1)).toLinearMap) V ∧
    σ ⟂ₘ weight V ∧ (∀ᵐ x ∂σ, ‖ν x‖ = 1) ∧
    firstVariation V X + (∫ x, ⟪H x, X x⟫_ℝ ∂weight V) = ∫ x, ⟪ν x, X x⟫_ℝ ∂σ ∧
    HasLocallyBoundedFirstVariationOn U V := by
  have hbound := h.locallyBounded
  obtain ⟨hV, _, _, _, hs, _, hu, ht⟩ := h
  refine ⟨hV.integrable_tangentialDivergence hX, hs, hu, ?_, hbound⟩
  rw [(ht hX).2.2, add_comm, add_neg_cancel_left]

example (hX : IsTestFieldOn U X) (hz : ∀ᵐ x ∂weight V, X x = 0)
    (hne : firstVariation V X ≠ 0) : ¬ HasMeanCurvatureOn U V H := by
  intro h
  apply hne
  have hi : (fun x ↦ ⟪H x, X x⟫_ℝ) =ᵐ[weight V] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hz] with x hx
    rw [hx, inner_zero_right]
  rw [(h.2.2 hX).2, integral_congr_ae hi, integral_zero, neg_zero]

example (h : HasOrthogonalMeanCurvatureOn U V H) :
    HasFirstVariationDecompositionOn U V H 0 ν ∧
    (∀ᵐ p ∂V, p.2.projection (H p.1) = 0) ∧ HasLocallyBoundedFirstVariationOn U V :=
  ⟨(hasFirstVariationDecompositionOn_zero_iff ν).mpr h.1, h.2, h.1.locallyBounded⟩

example : HasMeanCurvatureOn U V 0 ↔ IsStationaryOn U V := by
  rw [← hasOrthogonalMeanCurvatureOn_zero_iff]
  simp [HasOrthogonalMeanCurvatureOn]

example (hU : IsOpen U) :
    HasOrthogonalMeanCurvatureOn U (0 : Measure (E × OpenGA.Grassmannian E m)) 0 :=
  hasOrthogonalMeanCurvatureOn_zero_iff.mpr (isStationaryOn_zero hU)

#print axioms LeanGeometry.GMT.Varifold.IsTestFieldOn
#print axioms LeanGeometry.GMT.Varifold.tangentialDivergence
#print axioms LeanGeometry.GMT.Varifold.firstVariation
#print axioms LeanGeometry.GMT.Varifold.HasLocallyBoundedFirstVariationOn
#print axioms LeanGeometry.GMT.Varifold.IsStationaryOn
#print axioms LeanGeometry.GMT.Varifold.HasMeanCurvatureOn
#print axioms LeanGeometry.GMT.Varifold.HasFirstVariationDecompositionOn
#print axioms LeanGeometry.GMT.Varifold.HasOrthogonalMeanCurvatureOn
#print axioms LeanGeometry.GMT.Varifold.IsOn.integrable_tangentialDivergence
#print axioms LeanGeometry.GMT.Varifold.hasFirstVariationDecompositionOn_zero_iff
#print axioms LeanGeometry.GMT.Varifold.hasOrthogonalMeanCurvatureOn_zero_iff
#print axioms LeanGeometry.GMT.Varifold.isStationaryOn_zero
#print axioms LeanGeometry.GMT.Varifold.HasFirstVariationDecompositionOn.locallyBounded
#print axioms LeanGeometry.GMT.Varifold.HasMeanCurvatureOn.locallyBounded
