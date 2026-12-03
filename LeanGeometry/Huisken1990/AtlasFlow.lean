module

public import LeanGeometry.Huisken1990.ChartIntegration
public import LeanGeometry.Huisken1990.Monotonicity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! # Huisken's monotonicity formulas on a compact parametrized flow

A finite integration atlas describes the induced measure at each time. In a
material chart the parameter point stays fixed while the immersion evolves.
The reference density against which area is measured is time-independent.
-/

namespace LeanGeometry.Huisken1990

open Filter MeasureTheory Set Matrix
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A local material chart for equation (1) or (4), with dilation `k = 0` or
`k = 1` respectively. The area ratio uses the actual Gram determinant. Its
factor `c` converts coordinate Lebesgue density to the fixed reference density
at the chosen material point. -/
public structure MaterialChartAt {n : ℕ} (F N : ℝ × (Fin n → ℝ) → E)
    (H J : ℝ × (Fin n → ℝ) → ℝ) (k t : ℝ) (x : Fin n → ℝ) : Prop where
  immersion_smooth : ContDiffAt ℝ 2 F (t,x)
  normal_differentiable : DifferentiableAt ℝ N (t,x)
  curvature_differentiable : DifferentiableAt ℝ H (t,x)
  velocity : (fun z ↦ fderiv ℝ F z (1,0)) =ᶠ[𝓝 (t,x)] (fun z ↦ k • F z - H z • N z)
  area_in_coordinates : ∃ c : ℝ, 0 < c ∧ (fun s ↦ J (s,x)) =ᶠ[𝓝 t]
    (fun s ↦ c * Real.sqrt (chartMetric F (fun j ↦ Pi.single j 1) (s,x)).det)

private lemma spatial_derivative {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × X → V} {t : ℝ} {x : X}
    (hf : DifferentiableAt ℝ f (t,x)) (w : X) :
    fderiv ℝ (fun y ↦ f (t,y)) x w = fderiv ℝ f (t,x) (0,w) := by
  have h := hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  exact DFunLike.congr_fun h.fderiv w

private lemma spatial_trace {n : ℕ} {F N : ℝ × (Fin n → ℝ) → E} {t : ℝ} {x : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F (t,x)) (hN : DifferentiableAt ℝ N (t,x)) :
    let e : Fin n → (Fin n → ℝ) := fun j ↦ Pi.single j 1
    ((chartMetric F e (t,x))⁻¹ * chartSecondFundamental F N e (t,x)).trace =
      spatialChartMeanCurvature (fun y ↦ F (t,y)) (fun y ↦ N (t,y)) e x := by
  intro e
  let G := chartMetric F e (t,x)
  have hsym : Gᵀ = G := by ext i j; exact real_inner_comm _ _
  have hinv : G⁻¹ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym]
  have hindex (i j : Fin n) : G⁻¹ i j = G⁻¹ j i := congrFun (congrFun hinv j) i
  simp only [spatialChartMeanCurvature, dualTangent, spatial_derivative hF,
    spatial_derivative hN, sum_inner, real_inner_smul_left, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, chartSecondFundamental, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change G⁻¹ j i * _ = G⁻¹ i j * _
  rw [hindex j i, real_inner_comm]

namespace MaterialChartAt

/-- The local material velocity, positivity of the density, and its time
derivative follow from a spatially adapted slice of a material chart. -/
public theorem materialLaws {n : ℕ} {F N : ℝ × (Fin n → ℝ) → E}
    {H J : ℝ × (Fin n → ℝ) → ℝ} {t k : ℝ} {x : Fin n → ℝ}
    (M : MaterialChartAt F N H J k t x)
    (hind : LinearIndependent ℝ (fun i : Fin n ↦ fderiv ℝ (fun y ↦ F (t,y)) x (Pi.single i 1)))
    (horth : ∀ i : Fin n, ⟪fderiv ℝ (fun y ↦ F (t,y)) x (Pi.single i 1), N (t,x)⟫_ℝ = 0)
    (hmean : H (t,x) = spatialChartMeanCurvature (fun y ↦ F (t,y)) (fun y ↦ N (t,y))
      (fun j ↦ Pi.single j 1) x) :
    0 < J (t,x) ∧ HasDerivAt (fun s ↦ F (s,x)) ((-H (t,x)) • N (t,x) + k • F (t,x)) t ∧
      HasDerivAt (fun s ↦ J (s,x)) (((n : ℝ) * k - H (t,x)^2) * J (t,x)) t := by
  let e (i : Fin n) : Fin n → ℝ := Pi.single i 1
  have hF := M.immersion_smooth.differentiableAt (by norm_num)
  simp only [spatial_derivative hF] at hind horth
  have htrace := (spatial_trace hF M.normal_differentiable).trans hmean.symm
  have harea := hasDerivAt_chartArea_of_flow e M.immersion_smooth M.normal_differentiable
    M.curvature_differentiable M.velocity
    (fun i ↦ (real_inner_comm _ _).trans (horth i)) hind htrace
  obtain ⟨c, hc, hrep⟩ := M.area_in_coordinates
  have hp : 0 < (chartMetric F e (t,x)).det := (Matrix.posDef_gram_of_linearIndependent hind).det_pos
  have hJ : J (t,x) = c * Real.sqrt (chartMetric F e (t,x)).det := hrep.self_of_nhds
  refine ⟨hJ.symm ▸ mul_pos hc (Real.sqrt_pos.2 hp), ?_, ?_⟩
  · have ht := hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    convert ht using 1
    · rfl
    · rw [show fderiv ℝ F (t,x) (1,0) = _ from M.velocity.self_of_nhds]
      simp only [neg_smul, sub_eq_add_neg, add_comm]
  · apply ((harea.const_mul c).congr_of_eventuallyEq hrep).congr_deriv
    rw [hJ]
    simp only [Fintype.card_fin]
    ring

end MaterialChartAt

/-- Compact flow data in material coordinates. Each spatial slice carries an
integration atlas. A chart of that slice is held fixed in parameter space when
taking the time derivative. Thus charts chosen on different slices need not
coincide. -/
public structure CompactFlowAtlas (κ : Type*) [Fintype κ] (n : ℕ) (P E : Type*)
    [TopologicalSpace P] [MeasurableSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure P) (l r k : ℝ) where
  position : ℝ × P → E
  frame : ℝ → P → OrthonormalBasis (Fin (n+1)) ℝ E
  meanCurvature : ℝ × P → ℝ
  area : ℝ × P → ℝ
  position_cont : ContinuousOn position (Icc l r ×ˢ univ)
  normal_cont : ContinuousOn (fun z : ℝ × P ↦ frame z.1 z.2 0) (Icc l r ×ˢ univ)
  curvature_cont : ContinuousOn meanCurvature (Icc l r ×ˢ univ)
  area_cont : ContinuousOn area (Icc l r ×ˢ univ)
  atlas : ∀ t ∈ Icc l r, SurfaceIntegrationAtlas κ n P E μ (fun p ↦ position (t,p))
    (fun p ↦ meanCurvature (t,p)) (fun p ↦ area (t,p)) (frame t)
  material : ∀ t (ht : t ∈ Icc l r) (i : κ) (x : Fin n → ℝ),
    let c := (atlas t ht).chart i
    MaterialChartAt (fun z ↦ position (z.1,c z.2)) (fun z ↦ frame z.1 (c z.2) 0)
      (fun z ↦ meanCurvature (z.1,c z.2)) (fun z ↦ area (z.1,c z.2)) k t x

namespace CompactFlowAtlas

variable {κ P : Type*} [Fintype κ] [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [IsFiniteMeasure μ] {n : ℕ} {l r k : ℝ}

omit [CompactSpace P] [Nonempty P] [BorelSpace P] [IsFiniteMeasure μ] in
public theorem materialLaws (A : CompactFlowAtlas κ n P E μ l r k) (t : ℝ) (ht : t ∈ Icc l r)
    (p : P) :
    0 < A.area (t,p) ∧ HasDerivAt (fun s ↦ A.position (s,p))
      ((-A.meanCurvature (t,p)) • (A.frame t p 0) + k • A.position (t,p)) t ∧
    HasDerivAt (fun s ↦ A.area (s,p)) (((n : ℝ) * k - A.meanCurvature (t,p)^2) * A.area (t,p)) t := by
  let B := A.atlas t ht
  obtain ⟨i, x, rfl⟩ := B.cover p
  have hf := B.adapted i x
  exact (A.material t ht i x).materialLaws hf.1 hf.2.1 (B.curvature_chart i x)

omit [CompactSpace P] [Nonempty P] [MeasurableSpace P] [BorelSpace P] in
private theorem slice_cont {V : Type*} [TopologicalSpace V] {f : ℝ × P → V} {t : ℝ}
    (hf : ContinuousOn f (Icc l r ×ˢ univ)) (ht : t ∈ Icc l r) :
    Continuous (fun p ↦ f (t,p)) := by
  rw [← continuousOn_univ]
  exact hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ ↦ ⟨ht,trivial⟩)

/-- The slab for the Gaussian area formula. Closed first variation is obtained
from chart integration and cancellation of derivatives of the partition of unity. -/
public noncomputable def toSurfaceSlab (A : CompactFlowAtlas κ n P E μ l r k) :
    SurfaceSlab P E μ n l r where
  position := A.position
  normal := fun z ↦ A.frame z.1 z.2 0
  meanCurvature := A.meanCurvature
  area := A.area
  position_cont := A.position_cont
  normal_cont := A.normal_cont
  curvature_cont := A.curvature_cont
  area_cont := A.area_cont
  area_pos := fun t ht p ↦ (A.materialLaws t ht p).1
  frame := A.frame
  frame_normal := fun _ _ _ ↦ rfl
  firstVariation := fun t ht ↦ (A.atlas t ht).closedFirstVariation
    (slice_cont A.position_cont ht) (slice_cont A.normal_cont ht)
    (slice_cont A.curvature_cont ht) (slice_cont A.area_cont ht)

/-- The coordinate proof of closed first variation in the atlas fields. -/
public theorem firstVariation (A : CompactFlowAtlas κ n P E μ l r k) (t : ℝ) (ht : t ∈ Icc l r) :
    HasClosedFirstVariation μ (fun p ↦ A.position (t,p)) (fun p ↦ A.area (t,p))
      (fun p ↦ A.meanCurvature (t,p)) (A.frame t) :=
  A.toSurfaceSlab.firstVariation t ht

/-- Both evolution laws, including the material area derivative, are consequences
of the coordinate velocity and the time-independent reference density. -/
public theorem evolves (A : CompactFlowAtlas κ n P E μ l r k) : A.toSurfaceSlab.Evolves k :=
  fun t ht p ↦ (A.materialLaws t ht p).2

/-- Theorem 3.1 for a compact immersed flow with finite integration atlases and
smooth material charts. The origin is the center of the backward Gaussian. -/
public theorem gaussianArea_derivative (A : CompactFlowAtlas κ n P E μ l r 0) {T t : ℝ}
    (hl : l < t) (hr : t < r) (hT : r < T) :
    HasDerivAt (fun s ↦ ∫ p, backwardGaussian n T (A.position (s,p)) s * A.area (s,p) ∂μ)
      (-(∫ p, backwardGaussian n T (A.position (t,p)) t * A.area (t,p) *
        (A.meanCurvature (t,p) - (2 * (T-t))⁻¹ * ⟪A.position (t,p),A.frame t p 0⟫_ℝ)^2 ∂μ)) t :=
  A.toSurfaceSlab.hasDerivAt_gaussianArea A.evolves hl hr hT

/-- Corollary 3.2 for the material rescaled flow (4), with the paper's Gaussian
`exp(-|F|²/2)` and shrinker defect `H - ⟨F,ν⟩`. -/
public theorem rescaledArea_derivative (A : CompactFlowAtlas κ n P E μ l r 1) {t : ℝ}
    (hl : l < t) (hr : t < r) :
    HasDerivAt (fun s ↦ ∫ p, rescaledGaussian (A.position (s,p)) * A.area (s,p) ∂μ)
      (-(∫ p, rescaledGaussian (A.position (t,p)) * A.area (t,p) *
        (A.meanCurvature (t,p) - ⟪A.position (t,p),A.frame t p 0⟫_ℝ)^2 ∂μ)) t :=
  A.toSurfaceSlab.hasDerivAt_rescaledArea A.evolves hl hr

end CompactFlowAtlas

end LeanGeometry.Huisken1990
