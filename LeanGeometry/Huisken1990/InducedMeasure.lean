module

public import LeanGeometry.Huisken1990.ChartIntegration
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Induced area in material coordinates

The local measures are pushforwards into the parameter manifold. A point
covered by several charts is counted once. Different material points above
the same ambient point retain their separate contributions.
-/

namespace LeanGeometry.Huisken1990

open Set Function Filter MeasureTheory Matrix
open scoped Topology InnerProductSpace ENNReal

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "X" => Fin n → ℝ
local notation "e" => fun i : Fin n ↦ Pi.single i (1 : ℝ)

variable {P : Type*} [MeasurableSpace P]

/-- A finite Euclidean cover by material coordinates, with differentiable
changes on the overlaps. Only chart maps and transition regularity are data. -/
public structure MaterialCoordinates (m n : ℕ) (P : Type*) [MeasurableSpace P] where
  chart : Fin m → (Fin n → ℝ) → P
  embedding : ∀ i, MeasurableEmbedding (chart i)
  cover : ∀ p, ∃ i, p ∈ range (chart i)
  overlap_open : ∀ i j, IsOpen (chart i ⁻¹' range (chart j))
  transition : Fin m → Fin m → (Fin n → ℝ) → (Fin n → ℝ)
  coordinate : ∀ i j x, chart i x ∈ range (chart j) → chart j (transition i j x) = chart i x
  differentiable : ∀ i j x, chart i x ∈ range (chart j) → DifferentiableAt ℝ (transition i j) x

namespace MaterialCoordinates

variable {m : ℕ} (C : MaterialCoordinates m n P)

/-- The density of the pullback metric computed in one chart. -/
@[expose] public def density (F : P → E) (i : Fin m) (x : X) :=
  surfaceDensity (F ∘ C.chart i) e x

private theorem density_nonneg (F : P → E) (i : Fin m) (x : X) : 0 ≤ C.density F i x :=
  Real.sqrt_nonneg _

public theorem density_cont (F : P → E) (h : ∀ i, ContDiff ℝ 1 (F ∘ C.chart i)) (i : Fin m) :
    Continuous (C.density F i) := by
  apply Real.continuous_sqrt.comp
  apply Continuous.matrix_det
  apply continuous_matrix
  intro a b
  exact (((h i).continuous_fderiv one_ne_zero).clm_apply continuous_const).inner
    (((h i).continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- The two Gram densities on an overlap differ by the Jacobian of the
coordinate change. No orientation choice on the material chart is needed. -/
public theorem density_transition (F : P → E) (h : ∀ i, ContDiff ℝ 1 (F ∘ C.chart i))
    (i j : Fin m) {x : X} (hx : C.chart i x ∈ range (C.chart j)) :
    C.density F i x =
      |(fderiv ℝ (C.transition i j) x).det| * C.density F j (C.transition i j x) := by
  have he : F ∘ C.chart i =ᶠ[𝓝 x] (F ∘ C.chart j) ∘ C.transition i j :=
    ((C.overlap_open i j).eventually_mem hx).mono fun y hy => congrArg F (C.coordinate i j y hy).symm
  change surfaceDensity _ _ _ = _
  have he' := he.fderiv_eq (𝕜 := ℝ)
  unfold surfaceDensity
  rw [he']
  exact surfaceDensity_comp (C.differentiable i j x hx) ((h j).differentiable one_ne_zero _)

/-- The local chart measure on material space. -/
@[expose] public def chartMeasure (F : P → E) (i : Fin m) : Measure P :=
  (volume.withDensity (fun x ↦ ENNReal.ofReal (C.density F i x))).map (C.chart i)

/-- Enumerating a finite cover makes a disjoint measurable partition. -/
@[expose] public def inducedMeasure (F : P → E) : Measure P :=
  Measure.sum fun i ↦ (C.chartMeasure F i).restrict (disjointed (fun k ↦ range (C.chart k)) i)


private theorem measure_agrees_on (F : P → E) (h : ∀ i, ContDiff ℝ 1 (F ∘ C.chart i))
    (i j : Fin m) {u : Set P} (hu : MeasurableSet u)
    (hi : u ⊆ range (C.chart i)) (hj : u ⊆ range (C.chart j)) :
    C.chartMeasure F i u = C.chartMeasure F j u := by
  let s := C.chart i ⁻¹' u
  let g := C.transition i j
  have hmem {x : X} (hx : x ∈ s) := hj hx
  have hg : InjOn g s := by
    intro x hx y hy hxy
    apply (C.embedding i).injective
    exact (C.coordinate i j x (hmem hx)).symm.trans ((congrArg (C.chart j) hxy).trans (C.coordinate i j y (hmem hy)))
  have himage : g '' s = C.chart j ⁻¹' u := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change C.chart j (C.transition i j x) ∈ u
      rw [C.coordinate i j x (hmem hx)]
      exact hx
    · intro hy
      obtain ⟨x, he⟩ := hi hy
      have hx : x ∈ s := by change C.chart i x ∈ u; rw [he]; exact hy
      exact ⟨x,hx,(C.embedding j).injective ((C.coordinate i j x (hmem hx)).trans he)⟩
  have hs := (C.embedding i).measurable hu
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun x hx ↦ (C.differentiable i j x (hmem hx)).hasFDerivAt.hasFDerivWithinAt) hg
    (fun y ↦ ENNReal.ofReal (C.density F j y))
  rw [himage] at hcv
  simp only [chartMeasure, Measure.map_apply (C.embedding i).measurable hu,
    Measure.map_apply (C.embedding j).measurable hu, withDensity_apply _ hs,
    withDensity_apply _ ((C.embedding j).measurable hu)]
  rw [hcv]
  apply setLIntegral_congr_fun hs
  intro x hx
  dsimp only
  rw [C.density_transition F h i j (hmem hx), ENNReal.ofReal_mul (abs_nonneg _)]

/-- On every chart the glued area agrees with the original Gram pushforward. -/
public theorem inducedMeasure_restrict (F : P → E) (h : ∀ i, ContDiff ℝ 1 (F ∘ C.chart i))
    (j : Fin m) : (C.inducedMeasure F).restrict (range (C.chart j)) = C.chartMeasure F j := by
  let U := fun i ↦ range (C.chart i)
  let S := disjointed U
  have hU (i) : MeasurableSet (U i) := (C.embedding i).measurableSet_range
  have hS (i) : MeasurableSet (S i) := by
    change MeasurableSet (U i \ (Finset.Iio i).sup U)
    simpa only [Finset.sup_eq_iSup, iSup_eq_iUnion] using
      (hU i).diff (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hU k)
  have hcover : ⋃ i, S i = univ := by
    rw [iUnion_disjointed, eq_univ_iff_forall]
    exact fun p ↦ mem_iUnion.mpr (C.cover p)
  have hself : (C.chartMeasure F j).restrict (U j) = C.chartMeasure F j := by
    rw [chartMeasure, Measure.restrict_map (C.embedding j).measurable (hU j)]
    simp [U]
  conv_rhs => rw [← hself, ← Measure.restrict_univ (μ := (C.chartMeasure F j).restrict (U j)),
    ← hcover, Measure.restrict_iUnion (disjoint_disjointed U) hS]
  rw [inducedMeasure, Measure.restrict_sum _ (hU j)]
  congr 1
  funext i
  ext1 u hu
  simp only [Measure.restrict_apply hu, Measure.restrict_apply (hu.inter (hU j))]
  rw [Measure.restrict_apply (μ := C.chartMeasure F j) (hu.inter (hS i))]
  change C.chartMeasure F i ((u ∩ U j) ∩ S i) = C.chartMeasure F j ((u ∩ S i) ∩ U j)
  rw [inter_right_comm u (U j) (S i)]
  exact C.measure_agrees_on F h i j ((hu.inter (hS i)).inter (hU j))
    (fun _ hx ↦ disjointed_le U i hx.1.2) inter_subset_right

/-- Integration of a chart-supported test function against induced area.
In particular the chart change-of-area identity is a theorem for this measure. -/
public theorem integral_inducedMeasure (F : P → E) (h : ∀ i, ContDiff ℝ 1 (F ∘ C.chart i))
    (i : Fin m) (f : P → ℝ) (hf : support f ⊆ range (C.chart i)) :
    ∫ p, f p ∂(C.inducedMeasure F) = ∫ x, C.density F i x * f (C.chart i x) := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (C.density F i x)) := ENNReal.measurable_ofReal.comp (C.density_cont F h i).measurable
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := range (C.chart i)) (μ := C.inducedMeasure F) (fun p hp ↦ notMem_support.mp (fun h ↦ hp (hf h))),
    C.inducedMeasure_restrict F h i, chartMeasure, (C.embedding i).integral_map,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (C.density_nonneg F i _), smul_eq_mul]

private def chartIndex (p : P) := (C.cover p).choose
private def coord (p : P) : X := (C.cover p).choose_spec.choose

private theorem chart_coord (p : P) : C.chart (C.chartIndex p) (C.coord p) = p :=
  (C.cover p).choose_spec.choose_spec

/-- Density of the current immersion relative to a fixed reference immersion.
Both determinants are computed in the same material chart. -/
@[expose] public def areaRatio (F R : P → E) (p : P) : ℝ :=
  C.density F (C.cover p).choose (C.cover p).choose_spec.choose /
    C.density R (C.cover p).choose (C.cover p).choose_spec.choose

/-- Reference density positivity lets the change-of-chart Jacobian cancel. -/
public theorem areaRatio_chart (F R : P → E) (hF : ∀ i, ContDiff ℝ 1 (F ∘ C.chart i))
    (hR : ∀ i, ContDiff ℝ 1 (R ∘ C.chart i)) (hpos : ∀ i x, 0 < C.density R i x)
    (i : Fin m) (x : X) :
    C.areaRatio F R (C.chart i x) = C.density F i x / C.density R i x := by
  let p := C.chart i x
  let j := C.chartIndex p
  have hj : C.chart i x ∈ range (C.chart j) := ⟨C.coord p, C.chart_coord p⟩
  have hxy : C.transition i j x = C.coord p :=
    (C.embedding j).injective ((C.coordinate i j x hj).trans (C.chart_coord p).symm)
  have hd := C.density_transition R hR i j hj
  have hf := C.density_transition F hF i j hj
  rw [hxy] at hd hf
  have hv : |(fderiv ℝ (C.transition i j) x).det| ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hd
    exact (hpos i x).ne' hd
  change C.density F j (C.coord p) / C.density R j (C.coord p) = _
  rw [hf, hd, mul_div_mul_left _ _ hv]

/-- This supplies the entire change-of-area field of SurfaceIntegrationAtlas
with a reference measure constructed at a fixed immersion. -/
public theorem changeArea (F R : P → E) (hF : ∀ i, ContDiff ℝ 1 (F ∘ C.chart i))
    (hR : ∀ i, ContDiff ℝ 1 (R ∘ C.chart i)) (hpos : ∀ i x, 0 < C.density R i x)
    (i : Fin m) (f : P → ℝ) (hf : support f ⊆ range (C.chart i)) :
    (∫ p, C.areaRatio F R p * f p ∂(C.inducedMeasure R)) =
      ∫ x, C.density F i x * f (C.chart i x) := by
  rw [C.integral_inducedMeasure R hR i _ (fun p hp ↦ hf (by
    intro hz
    apply hp
    change _ * f p = 0
    rw [hz, mul_zero]))]
  apply integral_congr_ae
  filter_upwards with x
  rw [C.areaRatio_chart F R hF hR hpos]
  field_simp [(hpos i x).ne']

/-- Independence of the reference density factor from material time supplies
the local area representation used when differentiating the Gram determinant. -/
public theorem areaRatio_in_coordinates (F : ℝ → P → E) (R : P → E)
    (hF : ∀ t i, ContDiff ℝ 1 (F t ∘ C.chart i))
    (hR : ∀ i, ContDiff ℝ 1 (R ∘ C.chart i)) (hpos : ∀ i x, 0 < C.density R i x)
    (i : Fin m) (x : X) : ∃ c : ℝ, 0 < c ∧ ∀ t,
      C.areaRatio (F t) R (C.chart i x) = c * C.density (F t) i x := by
  exact ⟨_, inv_pos.mpr (hpos i x), fun t ↦ by
    rw [C.areaRatio_chart (F t) R (hF t) hR hpos, div_eq_inv_mul]⟩

/-- Smooth induced area is locally finite in the material topology. -/
public theorem locallyFinite_inducedMeasure [TopologicalSpace P]
    (ho : ∀ i, Topology.IsOpenEmbedding (C.chart i)) (F : P → E)
    (h : ∀ i, ContDiff ℝ 1 (F ∘ C.chart i)) : IsLocallyFiniteMeasure (C.inducedMeasure F) := by
  constructor
  intro p
  obtain ⟨i,x,rfl⟩ := C.cover p
  let K := Metric.closedBall x 1
  let U := C.chart i '' K
  have hK : IsCompact K := isCompact_closedBall _ _
  have hmK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hmU := (C.embedding i).measurableSet_image' hmK
  refine ⟨U, (ho i).isOpenMap.image_mem_nhds (Metric.closedBall_mem_nhds _ zero_lt_one), ?_⟩
  have he := congrArg (fun μ : Measure P ↦ μ U) (C.inducedMeasure_restrict F h i)
  have hsub : U ⊆ range (C.chart i) := image_subset_range ..
  simp only [Measure.restrict_apply hmU, inter_eq_left.mpr hsub, chartMeasure,
    Measure.map_apply (C.embedding i).measurable hmU, U,
    preimage_image_eq _ (C.embedding i).injective, withDensity_apply _ hmK] at he
  rw [he]
  have hint : IntegrableOn (C.density F i) K volume :=
    (C.density_cont F h i).continuousOn.integrableOn_compact hK
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (fun x => C.density_nonneg F i x))).symm ▸ ENNReal.ofReal_lt_top

/-- Compactness turns local finiteness of the induced volume into the finite
reference measure used by both Gaussian integrals. -/
public theorem finite_inducedMeasure [TopologicalSpace P] [CompactSpace P]
    (ho : ∀ i, Topology.IsOpenEmbedding (C.chart i)) (F : P → E)
    (h : ∀ i, ContDiff ℝ 1 (F ∘ C.chart i)) : IsFiniteMeasure (C.inducedMeasure F) := by
  let := C.locallyFinite_inducedMeasure ho F h
  infer_instance

end MaterialCoordinates
end
end LeanGeometry.Huisken1990
