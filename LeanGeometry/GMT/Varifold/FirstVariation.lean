module

public import LeanGeometry.GMT.Varifold.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Topology.Maps.Proper.Basic

/-! # First variation of a varifold on an open domain

The singular vector part is described by its total variation and a polar unit field.
The full first variation identity with a mean curvature field is the specialization
with zero singular measure. Normality is an additional condition on the joint measure.

See GMT-stack, *Varifolds and first variation*, for the sign convention and test class.
-/

namespace LeanGeometry.GMT.Varifold

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ}

/-- Compactly supported ambient test fields with support inside the domain. -/
@[expose] public def IsTestFieldOn (U : Set E) (X : E → E) : Prop :=
  ContDiff ℝ 1 X ∧ HasCompactSupport X ∧ tsupport X ⊆ U

/-- Trace of the ambient derivative projected to the plane. -/
@[expose] public noncomputable def tangentialDivergence (X : E → E)
    (p : E × OpenGA.Grassmannian E m) : ℝ :=
  LinearMap.trace ℝ E (p.2.projection.comp (fderiv ℝ X p.1)).toLinearMap

variable [MeasurableSpace E]

/-- First variation evaluated at an ambient test field. -/
@[expose] public noncomputable def firstVariation
    (V : Measure (E × OpenGA.Grassmannian E m)) (X : E → E) : ℝ :=
  ∫ p, tangentialDivergence X p ∂V

/-- On each compact subset the first variation is bounded on the unit ball of test fields
in the uniform norm, independently of their derivatives. -/
@[expose] public def HasLocallyBoundedFirstVariationOn (U : Set E)
    (V : Measure (E × OpenGA.Grassmannian E m)) : Prop :=
  IsOn U V ∧ ∀ K : Set E, IsCompact K → K ⊆ U →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : E → E, IsTestFieldOn K X →
      (∀ x, ‖X x‖ ≤ 1) → |firstVariation V X| ≤ C

/-- Vanishing first variation on all interior tests. -/
@[expose] public def IsStationaryOn (U : Set E)
    (V : Measure (E × OpenGA.Grassmannian E m)) : Prop :=
  IsOn U V ∧ ∀ ⦃X : E → E⦄, IsTestFieldOn U X → firstVariation V X = 0

/-- The entire first variation is represented by the negative of the mean curvature
field against the weight. This excludes a singular boundary term. -/
@[expose] public def HasMeanCurvatureOn (U : Set E)
    (V : Measure (E × OpenGA.Grassmannian E m)) (H : E → E) : Prop :=
  IsOn U V ∧ LocallyIntegrableOn H U (weight V) ∧
    ∀ ⦃X : E → E⦄, IsTestFieldOn U X →
      Integrable (fun x ↦ ⟪H x, X x⟫_ℝ) (weight V) ∧
      firstVariation V X = -∫ x, ⟪H x, X x⟫_ℝ ∂weight V

/-- The singular part has positive variation measure `σ` and polar field `ν`.
Its action on a test field is added to that of the absolutely continuous part. -/
@[expose] public def HasFirstVariationDecompositionOn (U : Set E)
    (V : Measure (E × OpenGA.Grassmannian E m)) (H : E → E) (σ : Measure E) (ν : E → E) : Prop :=
  IsOn U V ∧ LocallyIntegrableOn H U (weight V) ∧
    σ Uᶜ = 0 ∧ (∀ K : Set E, IsCompact K → K ⊆ U → σ K < ⊤) ∧
    σ ⟂ₘ weight V ∧ AEStronglyMeasurable ν σ ∧ (∀ᵐ x ∂σ, ‖ν x‖ = 1) ∧
    ∀ ⦃X : E → E⦄, IsTestFieldOn U X →
      Integrable (fun x ↦ ⟪H x, X x⟫_ℝ) (weight V) ∧
      Integrable (fun x ↦ ⟪ν x, X x⟫_ℝ) σ ∧
      firstVariation V X = -(∫ x, ⟪H x, X x⟫_ℝ ∂weight V) + ∫ x, ⟪ν x, X x⟫_ℝ ∂σ

/-- Boundaryless mean curvature normal to the plane at almost every position-plane pair. -/
@[expose] public def HasOrthogonalMeanCurvatureOn (U : Set E)
    (V : Measure (E × OpenGA.Grassmannian E m)) (H : E → E) : Prop :=
  HasMeanCurvatureOn U V H ∧ ∀ᵐ p ∂V, p.2.projection (H p.1) = 0

variable {U : Set E} {V : Measure (E × OpenGA.Grassmannian E m)} {H : E → E}

/-- Interior tests have integrable tangential divergence, even when the total mass
diverges near the boundary of the domain. -/
public theorem IsOn.integrable_tangentialDivergence [BorelSpace E] (h : IsOn U V)
    {X : E → E} (hX : IsTestFieldOn U X) : Integrable (tangentialDivergence X) V := by
  have hc : Continuous (tangentialDivergence (m := m) X) := by
    let b := stdOrthonormalBasis ℝ E
    have hd (p : E × OpenGA.Grassmannian E m) : tangentialDivergence X p =
        ∑ i, ⟪b i, p.2.projection (fderiv ℝ X p.1 (b i))⟫_ℝ :=
      LinearMap.trace_eq_sum_inner _ b
    rw [funext hd]
    refine continuous_finsetSum _ fun i _ ↦ continuous_const.inner ?_
    exact (OpenGA.Grassmannian.continuous_projection.comp continuous_snd).clm_apply
      (((hX.1.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_const)
  let K : Set (E × OpenGA.Grassmannian E m) := Prod.fst ⁻¹' tsupport X
  have hK : IsCompact K := isProperMap_fst_of_compactSpace.isCompact_preimage hX.2.1
  have hfin := h.2.2 (tsupport X) hX.2.1 hX.2.2
  rw [weight_apply V (isClosed_tsupport _).measurableSet] at hfin
  have hs : Function.support (tangentialDivergence X) ⊆ K := by
    intro p hp
    by_contra hx
    apply hp
    rw [tangentialDivergence, fderiv_of_notMem_tsupport ℝ (show p.1 ∉ tsupport X from hx)]
    simp
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    (hc.continuousOn.integrableOn_of_subset_isCompact hK hK.measurableSet Subset.rfl hfin.ne)

/-- With zero singular measure, the choice of polar field is immaterial. -/
@[simp] public theorem hasFirstVariationDecompositionOn_zero_iff (ν : E → E) :
    HasFirstVariationDecompositionOn U V H 0 ν ↔ HasMeanCurvatureOn U V H := by
  simp [HasFirstVariationDecompositionOn, HasMeanCurvatureOn]

/-- Stationarity is exactly the zero curvature case of the boundaryless identity. -/
@[simp] public theorem hasOrthogonalMeanCurvatureOn_zero_iff :
    HasOrthogonalMeanCurvatureOn U V 0 ↔ IsStationaryOn U V := by
  simp [HasOrthogonalMeanCurvatureOn, HasMeanCurvatureOn, IsStationaryOn,
    show LocallyIntegrableOn (0 : E → E) U (weight V) from locallyIntegrableOn_zero]

/-- The empty varifold is stationary on every open set. -/
public theorem isStationaryOn_zero (hU : IsOpen U) :
    IsStationaryOn U (0 : Measure (E × OpenGA.Grassmannian E m)) := by
  simp [IsStationaryOn, IsOn, weight, firstVariation, hU]

/-- A polar representation controls first variation by the integral of the curvature
norm and the mass of the singular part on each compact subset. -/
public theorem HasFirstVariationDecompositionOn.locallyBounded
    {σ : Measure E} {ν : E → E} (h : HasFirstVariationDecompositionOn U V H σ ν) :
    HasLocallyBoundedFirstVariationOn U V := by
  obtain ⟨hV, hH, _, hσ, _, _, hν, htest⟩ := h
  refine ⟨hV, fun K hK hKU ↦ ?_⟩
  have : IsFiniteMeasure (σ.restrict K) := isFiniteMeasure_restrict.mpr (hσ K hK hKU).ne
  refine ⟨(∫ x in K, ‖H x‖ ∂weight V) + ∫ _ in K, (1 : ℝ) ∂σ,
    add_nonneg (integral_nonneg fun x ↦ norm_nonneg _) (integral_nonneg fun _ ↦ zero_le_one),
    fun X hX hnorm ↦ ?_⟩
  have hzero (F : E → E) (x : E) (hx : x ∉ K) : ⟪F x, X x⟫_ℝ = 0 := by
    have hz : X x = 0 := Function.notMem_support.mp fun h ↦ hx (hX.2.2 (subset_tsupport X h))
    rw [hz, inner_zero_right]
  have hb (F : E → E) (x : E) : ‖⟪F x, X x⟫_ℝ‖ ≤ ‖F x‖ := by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hnorm x))
  have hXU : IsTestFieldOn U X := ⟨hX.1, hX.2.1, hX.2.2.trans hKU⟩
  rw [(htest hXU).2.2, ← Real.norm_eq_abs,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (hzero H),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (hzero ν)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg]
    exact norm_integral_le_of_norm_le (hH.integrableOn_compact_subset hKU hK).norm
      (Filter.Eventually.of_forall (hb H))
  · refine norm_integral_le_of_norm_le (integrable_const (1 : ℝ)) ?_
    filter_upwards [ae_restrict_of_ae hν] with x hx
    exact (hb ν x).trans_eq hx

/-- The full curvature identity gives locally bounded first variation. -/
public theorem HasMeanCurvatureOn.locallyBounded (h : HasMeanCurvatureOn U V H) :
    HasLocallyBoundedFirstVariationOn U V :=
  ((hasFirstVariationDecompositionOn_zero_iff 0).mpr h).locallyBounded

end LeanGeometry.GMT.Varifold
