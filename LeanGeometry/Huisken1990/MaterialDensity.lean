module

public import LeanGeometry.Huisken1990.InducedMeasure
public import LeanGeometry.Huisken1990.AtlasFlow

/-! # Material density on an open time interval

The ratio of the induced Gram densities of a moving immersion and a fixed
reference immersion is jointly continuous in time and material position.
At a fixed chart point its reference factor is constant in time.
-/

namespace LeanGeometry.Huisken1990.MaterialCoordinates

open Set Filter Function Topology
open scoped Topology ContDiff

variable {m n : ℕ} {P E : Type*} [MeasurableSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "X" => Fin n → ℝ
local notation "e" => fun i : Fin n ↦ Pi.single i (1 : ℝ)

variable (C : MaterialCoordinates m n P)

/-- An injective spatial differential gives a strictly positive Gram density. -/
public theorem density_pos_of_injective (F : P → E) (i : Fin m) (x : X)
    (hi : Injective (fderiv ℝ (F ∘ C.chart i) x)) : 0 < C.density F i x := by
  have hv : LinearIndependent ℝ (fun j : Fin n ↦ fderiv ℝ (F ∘ C.chart i) x (Pi.single j 1)) := by
    simpa [Function.comp_def, Pi.basisFun_apply] using
      (Pi.basisFun ℝ (Fin n)).linearIndependent.map'
        (fderiv ℝ (F ∘ C.chart i) x).toLinearMap (LinearMap.ker_eq_bot.mpr hi)
  exact Real.sqrt_pos.mpr (Matrix.posDef_gram_of_linearIndependent hv).det_pos

private theorem density_eq_chartMetric (F : ℝ × P → E) (i : Fin m) (t : ℝ) (x : X)
    (hF : DifferentiableAt ℝ (fun z : ℝ × X ↦ F (z.1, C.chart i z.2)) (t,x)) :
    C.density (fun p ↦ F (t,p)) i x =
      Real.sqrt (chartMetric (fun z ↦ F (z.1, C.chart i z.2)) e (t,x)).det := by
  have h := hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  have hs : fderiv ℝ ((fun p ↦ F (t,p)) ∘ C.chart i) x = _ := h.fderiv
  unfold density surfaceDensity chartMetric
  rw [hs]
  rfl

variable {U : Set ℝ}

private theorem smooth_slice (F : ℝ × P → E)
    (hF : ∀ i t, t ∈ U → ∀ x, ContDiffAt ℝ ∞ (fun z : ℝ × X ↦ F (z.1, C.chart i z.2)) (t,x))
    {t : ℝ} (ht : t ∈ U) (i : Fin m) :
    ContDiff ℝ 1 ((fun p ↦ F (t,p)) ∘ C.chart i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact ((hF i t ht x).of_le (by simp)).comp x (contDiffAt_const.prodMk contDiffAt_id)

private theorem areaRatio_chartMetric (F : ℝ × P → E) (R : P → E)
    (hF : ∀ i t, t ∈ U → ∀ x, ContDiffAt ℝ ∞ (fun z : ℝ × X ↦ F (z.1, C.chart i z.2)) (t,x))
    (hR : ∀ i, ContDiff ℝ 1 (R ∘ C.chart i))
    (hRi : ∀ i x, Injective (fderiv ℝ (R ∘ C.chart i) x))
    {t : ℝ} (ht : t ∈ U) (i : Fin m) (x : X) :
    C.areaRatio (fun p ↦ F (t,p)) R (C.chart i x) =
      Real.sqrt (chartMetric (fun z ↦ F (z.1, C.chart i z.2)) e (t,x)).det / C.density R i x := by
  rw [C.areaRatio_chart _ _ (C.smooth_slice F hF ht) hR
    (fun j y ↦ C.density_pos_of_injective R j y (hRi j y)),
    C.density_eq_chartMetric F i t x ((hF i t ht x).differentiableAt (by simp))]

/-- The area ratio in a material chart has the local representation used by
`MaterialChartAt.area_in_coordinates`, with a fixed positive reference factor. -/
public theorem areaRatio_material_chart (hU : IsOpen U) (F : ℝ × P → E) (R : P → E)
    (hF : ∀ i t, t ∈ U → ∀ x, ContDiffAt ℝ ∞ (fun z : ℝ × X ↦ F (z.1, C.chart i z.2)) (t,x))
    (hR : ∀ i, ContDiff ℝ 1 (R ∘ C.chart i))
    (hRi : ∀ i x, Injective (fderiv ℝ (R ∘ C.chart i) x))
    {t : ℝ} (ht : t ∈ U) (i : Fin m) (x : X) :
    ∃ c : ℝ, 0 < c ∧ (fun s ↦ C.areaRatio (fun p ↦ F (s,p)) R (C.chart i x)) =ᶠ[𝓝 t]
      (fun s ↦ c * Real.sqrt (chartMetric (fun z ↦ F (z.1, C.chart i z.2)) e (s,x)).det) := by
  refine ⟨(C.density R i x)⁻¹, inv_pos.mpr (C.density_pos_of_injective R i x (hRi i x)), ?_⟩
  filter_upwards [hU.mem_nhds ht] with s hs
  rw [C.areaRatio_chartMetric F R hF hR hRi hs i x, div_eq_inv_mul]

/-- Joint continuity in time and material position follows by computing both
Gram determinants in the same open chart at each point. -/
public theorem areaRatio_continuousOn [TopologicalSpace P] (hU : IsOpen U)
    (ho : ∀ i, IsOpenEmbedding (C.chart i)) (F : ℝ × P → E) (R : P → E)
    (hF : ∀ i t, t ∈ U → ∀ x, ContDiffAt ℝ ∞ (fun z : ℝ × X ↦ F (z.1, C.chart i z.2)) (t,x))
    (hR : ∀ i, ContDiff ℝ 1 (R ∘ C.chart i))
    (hRi : ∀ i x, Injective (fderiv ℝ (R ∘ C.chart i) x)) :
    ContinuousOn (fun z : ℝ × P ↦ C.areaRatio (fun p ↦ F (z.1,p)) R z.2) (U ×ˢ univ) := by
  rintro ⟨t,p⟩ ⟨ht,_⟩
  obtain ⟨i,x,rfl⟩ := C.cover p
  apply ContinuousAt.continuousWithinAt
  apply ((IsOpenEmbedding.id.prodMap (ho i)).continuousAt_iff (x := (t,x))).mp
  let G := chartMetric (fun z ↦ F (z.1, C.chart i z.2)) e
  have hG : ContinuousAt G (t,x) := by
    apply continuousAt_pi.mpr
    intro a
    apply continuousAt_pi.mpr
    intro b
    have h := (hF i t ht x).continuousAt_fderiv (by simp)
    exact (h.clm_apply continuousAt_const).inner (h.clm_apply continuousAt_const)
  have hdet : ContinuousAt (fun z ↦ (G z).det) (t,x) :=
    continuous_id.matrix_det.continuousAt.comp hG
  have hden := (C.density_cont R hR i).continuousAt.comp (continuous_snd.continuousAt (x := (t,x)))
  apply ((Real.continuous_sqrt.continuousAt.comp hdet).div hden
    (C.density_pos_of_injective R i x (hRi i x)).ne').congr_of_eventuallyEq
  filter_upwards [(hU.prod isOpen_univ).mem_nhds (show (t,x) ∈ U ×ˢ univ from ⟨ht,trivial⟩)] with z hz
  exact C.areaRatio_chartMetric F R hF hR hRi hz.1 i z.2

end LeanGeometry.Huisken1990.MaterialCoordinates
