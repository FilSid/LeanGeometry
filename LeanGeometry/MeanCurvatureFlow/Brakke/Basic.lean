module

public import LeanGeometry.GMT.Varifold.FirstVariation
public import LeanGeometry.GMT.Varifold.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Local integral Brakke flows without prescribed boundary

Ao Sun, GMT-stack, tag E7CE50A27004 (revision 6d830a85). We use ambient
representatives of measures on an open set. A spatial test sees only its
interior, even when the weight accumulates at the boundary. Time endpoint
values are actual measures, including at exceptional times.
-/

namespace LeanGeometry.MeanCurvatureFlow.Brakke

open GMT.Varifold MeasureTheory Set
open scoped CompactlySupported ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A C¹ test on the slab, represented by a function differentiable on a
neighborhood of each slab point. Nonnegativity is required only there.
The same compact subset of the open spatial domain works for all times. -/
@[expose] public def IsTestOn (U : Set E) (a b : ℝ) (φ : E × ℝ → ℝ) : Prop :=
  (∀ p ∈ U ×ˢ Icc a b, ContDiffAt ℝ 1 φ p ∧ 0 ≤ φ p) ∧
    ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧
      ∀ t ∈ Icc a b, ∀ x ∈ U, x ∉ K → φ (x, t) = 0

/-- Local form of the integrand in PaperLib's
`MeasureTheory.isIntegralBrakkeFlowOn_iff`. -/
@[expose] public noncomputable def integrand (H : ℝ → E → E) (φ : E × ℝ → ℝ)
    (t : ℝ) (x : E) : ℝ :=
  -‖H t x‖ ^ 2 * φ (x, t) + fderiv ℝ (fun y ↦ φ (y, t)) x (H t x) +
    deriv (fun s ↦ φ (x, s)) t

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The integrated inequality with well-defined endpoint and iterated integrals. -/
@[expose] public def SatisfiesInequality (μ : ℝ → Measure E) (H : ℝ → E → E)
    (a b : ℝ) (φ : E × ℝ → ℝ) : Prop :=
  Integrable (fun x ↦ φ (x, a)) (μ a) ∧ Integrable (fun x ↦ φ (x, b)) (μ b) ∧
  (∀ᵐ t ∂volume.restrict (Icc a b), Integrable (integrand H φ t) (μ t)) ∧
  IntegrableOn (fun t ↦ ∫ x, integrand H φ t x ∂μ t) (Icc a b) ∧
  (∫ x, φ (x, b) ∂μ b) - (∫ x, φ (x, a) ∂μ a) ≤
    ∫ t in Icc a b, ∫ x, integrand H φ t x ∂μ t

/-- The analytic and geometric conditions with fixed witnesses. The same
curvature field witnesses every slab. Spatial regularity of slices is only
required for almost every time. -/
public structure WithCurvature (m : ℕ) (U : Set E) (I : Set ℝ) (μ : ℝ → Measure E)
    (V : ℝ → Measure (E × OpenGA.Grassmannian E m)) (H : ℝ → E → E) : Prop where
  positive : 0 < m
  hypersurface : Module.finrank ℝ E = m + 1
  domain : IsOpen U
  interval : OrdConnected I
  outside : ∀ t ∈ I, μ t Uᶜ = 0
  weaklyMeasurable : ∀ f : C_c(E, ℝ), tsupport f ⊆ U →
    AEStronglyMeasurable (fun t ↦ ∫ x, f x ∂μ t) (volume.restrict I)
  measurableCurvature : Measurable (Function.uncurry H)
  slices : ∀ᵐ t ∂volume.restrict I, IsIntegralOn U (V t) ∧ μ t = weight (V t) ∧
    HasOrthogonalMeanCurvatureOn U (V t) (H t)
  mass : ∀ a b, Icc a b ⊆ I → ∀ K : Set E, IsCompact K → K ⊆ U →
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ Icc a b, μ t K ≤ C
  energy : ∀ a b, Icc a b ⊆ I → ∀ K : Set E, IsCompact K → K ⊆ U →
    (∫⁻ t in Icc a b, ∫⁻ x in K, ENNReal.ofReal (‖H t x‖ ^ 2) ∂μ t) < ⊤
  test : ∀ a b, a ≤ b → Icc a b ⊆ I → ∀ φ, IsTestOn U a b φ →
    SatisfiesInequality μ H a b φ

/-- A boundaryless integral Brakke flow on an open set and time interval.
The motion is determined by the weights, with no time continuity assumption. -/
@[expose] public def IsIntegralBrakkeFlowOn (m : ℕ) (U : Set E) (I : Set ℝ)
    (μ : ℝ → Measure E) : Prop :=
  ∃ V H, WithCurvature m U I μ V H

variable {U : Set E} {I J : Set ℝ} {μ : ℝ → Measure E} {m : ℕ}

/-- Local finiteness holds even at exceptional times, by applying the
uniform bound to the singleton interval. -/
public theorem WithCurvature.finite {V : ℝ → Measure (E × OpenGA.Grassmannian E m)}
    {H : ℝ → E → E} (h : WithCurvature m U I μ V H) {t : ℝ} (ht : t ∈ I)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) : μ t K < ⊤ := by
  obtain ⟨_, hC, hb⟩ := h.mass t t (by simpa using ht) K hK hKU
  exact (hb t (left_mem_Icc.mpr le_rfl)).trans_lt hC

/-- Restrict in time, retaining both endpoint measures of every subinterval. -/
public theorem IsIntegralBrakkeFlowOn.mono (h : IsIntegralBrakkeFlowOn m U I μ)
    (hJ : OrdConnected J) (hJI : J ⊆ I) : IsIntegralBrakkeFlowOn m U J μ := by
  obtain ⟨V, H, h⟩ := h
  have hle := Measure.restrict_mono (μ := (volume : Measure ℝ)) hJI le_rfl
  exact ⟨V, H, h.positive, h.hypersurface, h.domain, hJ,
    fun t ht ↦ h.outside t (hJI ht),
    fun f hf ↦ (h.weaklyMeasurable f hf).mono_measure hle, h.measurableCurvature,
    ae_mono hle h.slices, fun a b hab ↦ h.mass a b (hab.trans hJI),
    fun a b hab ↦ h.energy a b (hab.trans hJI),
    fun a b hab hsub ↦ h.test a b hab (hsub.trans hJI)⟩

end LeanGeometry.MeanCurvatureFlow.Brakke
