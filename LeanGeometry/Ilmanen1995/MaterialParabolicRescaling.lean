module

public import LeanGeometry.Ilmanen1995.AmbientCurvatureScaling
public import LeanGeometry.Ilmanen1995.NormalizedRadialCoarea
public import LeanGeometry.Ilmanen1995.WeakAreaBlowup
import Mathlib.Tactic.FieldSimp

/-! # Parabolic zoom on material immersions and curvature measures -/

namespace LeanGeometry.Ilmanen1995

open Function Filter Huisken1990 MeasureTheory Set
open scoped ContDiff ENNReal Topology

variable {M E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rescaled material parametrization keeps each material point fixed. -/
@[expose] public noncomputable def parabolicMaterialPosition (y : E)
    (s scale : ℝ) (F : ℝ × M → E) (z : ℝ × M) : E :=
  scale⁻¹ • (F (s + scale ^ 2 * z.1, z.2) - y)

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

private noncomputable def parabolicTimeChart (s scale : ℝ) (z : ℝ × X) : ℝ × X :=
  (s + scale ^ 2 * z.1, z.2)

private theorem fderiv_parabolicMaterialPosition (y : E) (s scale : ℝ)
    {F : ℝ × X → E} {z : ℝ × X}
    (hF : DifferentiableAt ℝ F (parabolicTimeChart s scale z)) (v : ℝ × X) :
    fderiv ℝ (parabolicMaterialPosition y s scale F) z v =
      scale⁻¹ • fderiv ℝ F (parabolicTimeChart s scale z) (scale ^ 2 * v.1,v.2) := by
  have hA := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_smul (scale ^ 2)).const_add s
  have hL := hA.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have h := ((hF.hasFDerivAt.comp z hL).sub_const y).const_smul scale⁻¹
  change fderiv ℝ (scale⁻¹ • (fun x ↦ (F ∘ parabolicTimeChart s scale) x - y)) z v = _
  rw [h.fderiv]
  rfl

/-- A fixed parabolic zoom preserves the regular chart vector MCF equation.
Both the time derivative and the vector mean curvature are multiplied by
the same factor `scale`. -/
public theorem material_chart_mcf_parabolicRescale [FiniteDimensional ℝ E]
    {I : Set ℝ} {U : Set X} (hI : IsOpen I) (hU : IsOpen U) {F : ℝ × X → E}
    (e : Fin 2 → X) (y : E) (s : ℝ) {scale : ℝ} (hscale : 0 < scale)
    (hF : ContDiffOn ℝ 2 F (I ×ˢ U))
    (hImm : ∀ z ∈ I ×ˢ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ F z (0,e i)))
    (hFlow : ∀ z ∈ I ×ˢ U, fderiv ℝ F z (1,0) =
      chartMeanCurvatureVector (fun w ↦ F (z.1,w)) e z.2) :
    let J := (fun u ↦ s + scale ^ 2 * u) ⁻¹' I
    let G := parabolicMaterialPosition y s scale F
    ContDiffOn ℝ 2 G (J ×ˢ U) ∧
      (∀ z ∈ J ×ˢ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ G z (0,e i))) ∧
      (∀ z ∈ J ×ˢ U, fderiv ℝ G z (1,0) =
        chartMeanCurvatureVector (fun w ↦ G (z.1,w)) e z.2) := by
  intro J G
  have hTime : ContDiff ℝ 2 (fun z : ℝ × X ↦ s + scale ^ 2 * z.1) :=
    contDiff_const.add (contDiff_const.mul contDiff_fst)
  have hT : ContDiff ℝ 2 (parabolicTimeChart s scale : ℝ × X → ℝ × X) :=
    hTime.prodMk contDiff_snd
  have hTMaps : MapsTo (parabolicTimeChart s scale) (J ×ˢ U) (I ×ˢ U) :=
    fun _ hz ↦ ⟨hz.1,hz.2⟩
  have hD (z : ℝ × X) (hz : z ∈ J ×ˢ U) : DifferentiableAt ℝ F (parabolicTimeChart s scale z) :=
    ((hF.differentiableOn (by decide)).differentiableAt
      ((hI.prod hU).mem_nhds (hTMaps hz)))
  have hBasis (z : ℝ × X) (hz : z ∈ J ×ˢ U) : LinearIndependent ℝ
      (fun i ↦ fderiv ℝ G z (0,e i)) := by
    simp_rw [show ∀ v, fderiv ℝ G z v =
      scale⁻¹ • fderiv ℝ F (parabolicTimeChart s scale z) (scale ^ 2 * v.1,v.2) from
      fderiv_parabolicMaterialPosition y s scale (hD z hz)]
    let v (i : Fin 2) := fderiv ℝ F (parabolicTimeChart s scale z) (0,e i)
    let c : ℝˣ := Units.mk0 scale⁻¹ (inv_ne_zero hscale.ne')
    have hV : LinearIndependent ℝ ((fun _ : Fin 2 ↦ c) • v) :=
      (hImm _ (hTMaps hz)).units_smul _
    have he : ((fun _ : Fin 2 ↦ c) • v) = (fun i ↦ scale⁻¹ • v i) := by
      funext i
      rfl
    rw [he] at hV
    simpa only [mul_zero,v] using hV
  refine ⟨contDiffOn_const.smul ((hF.comp hT.contDiffOn hTMaps).sub contDiffOn_const),hBasis,?_⟩
  intro z hz
  let q := parabolicTimeChart s scale z
  have hSol := hFlow q (hTMaps hz)
  have hVec (v : X) : fderiv ℝ (fun w ↦ F (q.1,w)) q.2 v = fderiv ℝ F q (0,v) :=
    DFunLike.congr_fun ((hD z hz).hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv v
  have hFrame : LinearIndependent ℝ
      (fun i ↦ fderiv ℝ (fun w ↦ F (q.1,w) - y) q.2 (e i)) := by
    simpa only [fderiv_sub_const,hVec] using hImm q (hTMaps hz)
  change fderiv ℝ (parabolicMaterialPosition y s scale F) z (1,0) =
    chartMeanCurvatureVector (scale⁻¹ • (fun w ↦ F (q.1,w) - y)) e q.2
  rw [fderiv_parabolicMaterialPosition y s scale (hD z hz),
    chartMeanCurvatureVector_ambient_smul _ _ _ hFrame (inv_ne_zero hscale.ne'),
    inv_inv, chartMeanCurvatureVector_sub_const]
  change scale⁻¹ • fderiv ℝ F q (scale ^ 2 * 1,0) = _
  have he : ((scale ^ 2 * 1), (0 : X)) = scale ^ 2 • ((1 : ℝ), (0 : X)) := by
    simp [Prod.smul_mk,smul_eq_mul]
  rw [he,map_smul,smul_smul,hSol]
  congr 1
  field_simp [hscale.ne']

/-- At a material point, parabolic zoom multiplies the actual squared
second fundamental form of the spatial chart by the square of the original
scale parameter. -/
public theorem chartSecondFundamentalSq_parabolicMaterialPosition [FiniteDimensional ℝ E]
    (y : E) (s : ℝ) {scale : ℝ} (hscale : 0 < scale) (t : ℝ)
    (F : ℝ × X → E) (b : Module.Basis (Fin 2) ℝ X) (z : X)
    (hImm : LinearIndependent ℝ (fun i ↦
      fderiv ℝ (fun w ↦ F (s + scale ^ 2 * t,w)) z (b i))) :
    chartSecondFundamentalSq (fun w ↦ parabolicMaterialPosition y s scale F (t,w)) b z =
      scale ^ 2 * chartSecondFundamentalSq (fun w ↦ F (s + scale ^ 2 * t,w)) b z := by
  let f (w : X) := F (s + scale ^ 2 * t,w)
  change chartSecondFundamentalSq (scale⁻¹ • (fun w ↦ f w-y)) b z =
    scale ^ 2 * chartSecondFundamentalSq f b z
  have hCentered : LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun w ↦ f w-y) z (b i)) := by
    simpa only [fderiv_sub_const] using hImm
  rw [chartSecondFundamentalSq_ambient_smul _ _ _ hCentered (inv_ne_zero hscale.ne'),
    inv_inv, chartSecondFundamentalSq_sub_const]

variable [MeasurableSpace M] [MeasurableSpace E] [BorelSpace E]

/-- Taking the ambient pushforward of rescaled material area agrees with
the literal parabolic area zoom at the corresponding time. -/
public theorem map_parabolicMaterialPosition
    (y : E) (s scale t : ℝ) (F : ℝ × M → E) (hF : Measurable F)
    (μ : ℝ → Measure M) :
    (ENNReal.ofReal (scale⁻¹ ^ 2) • μ (s + scale ^ 2 * t)).map
        (fun x ↦ parabolicMaterialPosition y s scale F (t,x)) =
      parabolicAreaFlowRescale y s scale
        (fun u ↦ (μ u).map fun x ↦ F (u,x)) t := by
  have hFt : Measurable (fun x ↦ F (s + scale ^ 2*t,x)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hZ : Measurable (fun x : E ↦ scale⁻¹ • (x-y)) :=
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  change (ENNReal.ofReal (scale⁻¹ ^ 2) • μ (s + scale ^ 2 * t)).map
    ((fun x ↦ scale⁻¹ • (x-y)) ∘ (fun x ↦ F (s + scale ^ 2*t,x))) = _
  rw [parabolicAreaFlowRescale,parabolicAreaRescale,
    Measure.map_smul _ (hZ.comp hFt).aemeasurable,Measure.map_map hZ hFt]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The measure inside the material pushforward above has the transformed
Gram area density in an actual material chart. -/
public theorem restrict_parabolicMaterialPosition_gramArea
    (y : E) (s scale t : ℝ) (F : ℝ × M → E) (μ : ℝ → Measure M)
    (U : Set M) (V : Set (ℝ × ℝ)) (p : ℝ × ℝ → M) (hp : Measurable p)
    (hμ : (μ (s + scale ^ 2*t)).restrict U =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s + scale ^ 2*t,p z)) V)).map p) :
    (ENNReal.ofReal (scale⁻¹ ^ 2) • μ (s + scale ^ 2*t)).restrict U =
      (volume.withDensity (coareaAreaDensity
        (fun z ↦ parabolicMaterialPosition y s scale F (t,p z)) V)).map p :=
  normalized_gramArea_restrict (μ (s + scale ^ 2*t)) U V p hp
    (fun x ↦ F (s + scale ^ 2*t,x)) hμ y scale⁻¹

/-- The material curvature energy measure in dimension two is unchanged
by the reciprocal area and curvature-squared scales. A measurable
density can weight it before pushing to ambient space, retaining the
curvature of each sheet. -/
public theorem withDensity_parabolicCurvatureEnergy (μ : Measure M) (A₂ : M → ℝ)
    {scale : ℝ} (hscale : 0 < scale) :
    (ENNReal.ofReal (scale⁻¹ ^ 2) • μ).withDensity
      (fun x ↦ ENNReal.ofReal (scale ^ 2 * A₂ x)) =
      μ.withDensity (fun x ↦ ENNReal.ofReal (A₂ x)) := by
  have hden : (fun x ↦ ENNReal.ofReal (scale ^ 2 * A₂ x)) =
      ENNReal.ofReal (scale ^ 2) • (fun x ↦ ENNReal.ofReal (A₂ x)) := by
    funext x
    exact ENNReal.ofReal_mul (sq_nonneg _)
  rw [hden,withDensity_smul_measure,withDensity_smul' _ _ ENNReal.ofReal_ne_top,smul_smul,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, inv_mul_cancel₀ hscale.ne',
    one_pow, ENNReal.ofReal_one, one_smul]

/-- Curvature concentration measures are transported by the spatial zoom
without an area prefactor. Unlike the ordinary mass pushforward, their
weights are assigned on the material surface first. -/
public theorem map_parabolicCurvatureEnergy (y : E) (s scale t : ℝ)
    (hscale : 0 < scale) (F : ℝ × M → E) (hF : Measurable F)
    (μ : Measure M) (A₂ : M → ℝ) :
    ((ENNReal.ofReal (scale⁻¹ ^ 2) • μ).withDensity
      (fun x ↦ ENNReal.ofReal (scale ^ 2 * A₂ x))).map
        (fun x ↦ parabolicMaterialPosition y s scale F (t,x)) =
      ((μ.withDensity (fun x ↦ ENNReal.ofReal (A₂ x))).map
        (fun x ↦ F (s + scale ^ 2 * t,x))).map (fun x ↦ scale⁻¹ • (x-y)) := by
  have hFt : Measurable (fun x ↦ F (s + scale ^ 2*t,x)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hZ : Measurable (fun x : E ↦ scale⁻¹ • (x-y)) :=
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  rw [withDensity_parabolicCurvatureEnergy μ A₂ hscale,Measure.map_map hZ hFt]
  rfl

end LeanGeometry.Ilmanen1995
