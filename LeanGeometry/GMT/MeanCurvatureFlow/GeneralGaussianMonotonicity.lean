module

public import LeanGeometry.GMT.MeanCurvatureFlow.GeneralFlow
import LeanGeometry.GMT.MeanCurvatureFlow.VectorClosedVariation
import LeanGeometry.Geometry.Submanifold.Variation.VectorTransport
import LeanGeometry.GMT.MeanCurvatureFlow.AreaGluing
public import LeanGeometry.MeanCurvatureFlow.Gaussian
import LeanGeometry.GMT.MeanCurvatureFlow.GaussianRegularity
import LeanGeometry.GMT.MeanCurvatureFlow.ChartIntegrandContinuity
import LeanGeometry.GMT.MeanCurvatureFlow.SumNonpositive
import LeanGeometry.GMT.MeanCurvatureFlow.GeneralPointwiseComparison

namespace LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow
open Set Filter Function Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace
open LeanGeometry.Huisken1990 LeanGeometry.Ilmanen1995
noncomputable section
local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "X(" n ")" => (Fin n → ℝ)
local notation "e(" n ")" => (fun i : Fin n ↦ (Pi.single i (1 : ℝ) : X(n)))
variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P]
  [IsManifold 𝓘(ℝ, V(n)) ∞ P] [CompactSpace P] [T2Space P]
  [MeasurableSpace P] [BorelSpace P] {U : Set ℝ}

private theorem spatial_derivative {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × X → E} {t : ℝ} {x : X}
    (hf : DifferentiableAt ℝ f (t,x)) (w : X) :
    fderiv ℝ (fun y ↦ f (t,y)) x w = fderiv ℝ f (t,x) (0,w) := by
  have h := hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  exact DFunLike.congr_fun h.fderiv w

/-- At any regular time before the pole, the true moving induced Gaussian
area has a nonpositive derivative. No global normal or restriction on
tangential material velocity is required. -/
public theorem gaussianArea_has_nonpositive_derivative (A : GeneralSmoothFlow n P U)
    (hU : IsOpen U) (y : V(n+1)) {t₀ t : ℝ} (ht : t ∈ U) (ht₀ : t < t₀) :
    ∃ d, HasDerivAt (fun u ↦ ∫ p, backwardGaussian n t₀ (A.position (u,p) - y) u ∂(A.inducedArea u)) d t ∧ d ≤ 0 := by
  let B := classicalMaterialCover n P
  let C := B.coords
  obtain ⟨w, hwc, hwpos, hw, hwsub, hwcomp, hwsum⟩ :=
    exists_material_partition C B.open_chart B.smooth_chart
  let I := U ∩ Iio t₀
  have hI : IsOpen I := hU.inter isOpen_Iio
  have htI : t ∈ I := ⟨ht,ht₀⟩
  let F (i : Fin B.count) (z : ℝ × X(n)) := A.position (z.1,C.chart i z.2)
  have hF (i) : ContDiffOn ℝ 2 (F i) (I ×ˢ univ) := by
    intro z hz
    exact ((A.smooth_material_position B hU hz.1.1 i z.2).of_le (by simp)).contDiffWithinAt
  have hframe (i) (z : ℝ × X(n)) (hz : z ∈ I ×ˢ univ) :
      LinearIndependent ℝ (fun j ↦ fderiv ℝ (F i) z (0,e(n) j)) := by
    have hd := ((hF i z hz).contDiffAt ((hI.prod isOpen_univ).mem_nhds hz)).differentiableAt (by norm_num)
    have heq (j : Fin n) : fderiv ℝ (F i) z (0,e(n) j) =
        fderiv ℝ (fun x ↦ F i (z.1,x)) z.2 (e(n) j) := (spatial_derivative hd _).symm
    simp_rw [heq]
    exact A.chart_tangent_linearIndependent B hU hz.1.1 i z.2
  let ψ (i : Fin B.count) (z : ℝ × X(n)) := backwardGaussian n t₀ (F i z - y) z.1
  have hψ (i) : ContDiffOn ℝ 1 (ψ i) (I ×ˢ univ) :=
    contDiffOn_centeredBackwardGaussian n t₀ y ((hF i).of_le (by norm_num)) (fun _ hz ↦ hz.1.2)
  let Q (p : P) := backwardGaussian n t₀ (A.position (t,p) - y) t
  let V (p : P) := deriv (fun s ↦ A.position (s,p)) t
  let Z (p : P) := Q p • (V p + (2 * (t₀-t))⁻¹ • (A.position (t,p) - y))
  have hp : Continuous (fun p ↦ A.position (t,p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨i,x,rfl⟩ := C.cover p
    apply (B.open_chart i).continuousAt_iff.mp
    exact (A.smooth_chart_position B hU ht i).continuous.continuousAt
  have hQ : Continuous Q := by
    dsimp [Q, backwardGaussian]
    fun_prop
  have hZ : Continuous Z := by
    have hv := A.continuous_velocity hU ht
    dsimp [Z, V]
    fun_prop
  have hQchart (i : Fin B.count) : ContDiff ℝ 1 (fun x ↦ ψ i (t,x)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact ((hψ i (t,x) ⟨htI,trivial⟩).contDiffAt
      ((hI.prod isOpen_univ).mem_nhds ⟨htI,trivial⟩)).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
  have hZchart (i : Fin B.count) : ContDiff ℝ 1 (Z ∘ C.chart i) := by
    have hPchart : ContDiff ℝ 1 (fun x ↦ A.position (t,C.chart i x)) :=
      (A.smooth_chart_position B hU ht i).of_le (by norm_num)
    have hVel := A.smooth_chart_velocity B hU ht i
    dsimp [Z, Q, V, Function.comp_def]
    change ContDiff ℝ 1 (fun x ↦ ψ i (t,x) •
      (deriv (fun s ↦ A.position (s,C.chart i x)) t +
        (2 * (t₀-t))⁻¹ • (A.position (t,C.chart i x) - y)))
    exact (hQchart i).smul (hVel.add ((hPchart.sub contDiff_const).const_smul (2 * (t₀-t))⁻¹))
  have hclosed : (∑ i, ∫ x, (w i ∘ C.chart i) x *
      (C.density (fun p ↦ A.position (t,p)) i x *
        (chartTangentDivergence ((fun p ↦ A.position (t,p)) ∘ C.chart i) e(n) (Z ∘ C.chart i) x +
          ⟪chartMeanCurvatureVector ((fun p ↦ A.position (t,p)) ∘ C.chart i) e(n) x,
            (Z ∘ C.chart i) x⟫_ℝ))) = 0 :=
    sum_material_firstVariation C B.open_chart _ Z w
      (fun i ↦ (A.smooth_chart_position B hU ht i).of_le (by norm_num))
      hZchart hZ (A.chart_position_fderiv_injective B hU ht)
      (A.chart_tangent_linearIndependent B hU ht) hw hwsub hwcomp hwsum
  let J (i : Fin B.count) (z : ℝ × X(n)) := Real.sqrt (chartMetric (F i) e(n) z).det
  have hdensity (i : Fin B.count) (x : X(n)) :
      C.density (fun p ↦ A.position (t,p)) i x = J i (t,x) := by
    have hf := ((hF i (t,x) ⟨htI,trivial⟩).contDiffAt
      ((hI.prod isOpen_univ).mem_nhds ⟨htI,trivial⟩)).differentiableAt (by norm_num)
    have hv : (fun j : Fin n ↦ fderiv ℝ (fun z ↦ F i (t,z)) x (e(n) j)) =
        (fun j : Fin n ↦ fderiv ℝ (F i) (t,x) (0,e(n) j)) := funext (fun j ↦ spatial_derivative hf (e(n) j))
    simp only [MaterialCoordinates.density, surfaceDensity, J, chartMetric]
    change Real.sqrt (Matrix.gram ℝ (fun j : Fin n ↦ fderiv ℝ (fun z ↦ F i (t,z)) x (e(n) j))).det =
      Real.sqrt (Matrix.gram ℝ (fun j : Fin n ↦ fderiv ℝ (F i) (t,x) (0,e(n) j))).det
    rw [hv]
  have hdψ (i : Fin B.count) : Continuous (fun x ↦ fderiv ℝ (ψ i) (t,x) (1,0)) := by
    have hc : ContinuousOn (fun z : ℝ × X(n) ↦ fderiv ℝ (ψ i) z (1,0)) (I ×ˢ univ) :=
      ((hψ i).continuousOn_fderiv_of_isOpen (hI.prod isOpen_univ) le_rfl).clm_apply continuousOn_const
    have hcomp : ContinuousOn (fun x : X(n) ↦ fderiv ℝ (ψ i) (t,x) (1,0)) univ := hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ ↦ show (t,x) ∈ I ×ˢ univ from ⟨htI,trivial⟩)
    exact continuousOn_univ.mp hcomp
  let D (i : Fin B.count) := ∫ x, (w i ∘ C.chart i) x *
      ((fderiv ℝ (ψ i) (t,x) (1,0) + ψ i (t,x) *
        chartTangentDivergence (fun x ↦ F i (t,x)) e(n)
          (fun x ↦ fderiv ℝ (F i) (t,x) (1,0)) x) * J i (t,x))
  let ff (i : Fin B.count) (x : X(n)) := (w i ∘ C.chart i) x *
    ((fderiv ℝ (ψ i) (t,x) (1,0) + ψ i (t,x) *
      chartTangentDivergence (fun x ↦ F i (t,x)) e(n)
        (fun x ↦ fderiv ℝ (F i) (t,x) (1,0)) x) * J i (t,x))
  let gg (i : Fin B.count) (x : X(n)) := (w i ∘ C.chart i) x *
    (C.density (fun p ↦ A.position (t,p)) i x *
      (chartTangentDivergence ((fun p ↦ A.position (t,p)) ∘ C.chart i) e(n) (Z ∘ C.chart i) x +
        ⟪chartMeanCurvatureVector ((fun p ↦ A.position (t,p)) ∘ C.chart i) e(n) x,
          (Z ∘ C.chart i) x⟫_ℝ))
  have hcont (i : Fin B.count) : Continuous (ff i) ∧ Continuous (gg i) := by
    have hv : (fun x ↦ fderiv ℝ (F i) (t,x) (1,0)) = V ∘ C.chart i :=
      funext fun x ↦ (A.material_velocity_eq B hU ht i x).symm
    have hc := continuous_chart_transport_and_variation
      ((fun p ↦ A.position (t,p)) ∘ C.chart i) (V ∘ C.chart i) (Z ∘ C.chart i)
      e(n) (w i ∘ C.chart i) (fun x ↦ ψ i (t,x))
      (fun x ↦ fderiv ℝ (ψ i) (t,x) (1,0))
      ((A.smooth_chart_position B hU ht i).of_le (by norm_num))
      (A.smooth_chart_velocity B hU ht i) (hZchart i)
      (A.chart_tangent_linearIndependent B hU ht i) (hw i i).continuous (hQchart i).continuous (hdψ i)
    have hfun : (fun x ↦ F i (t,x)) = ((fun p ↦ A.position (t,p)) ∘ C.chart i) := rfl
    constructor
    · simpa only [ff, hv, hfun, ← hdensity i, MaterialCoordinates.density] using hc.1
    · exact hc.2
  have hDi (i) : HasDerivAt
      (fun s ↦ ∫ x, (w i ∘ C.chart i) x * (ψ i (s,x) * J i (s,x))) (D i) t :=
    hasDerivAt_integral_chartArea_of_vector_velocity volume e(n) hI isOpen_univ htI
      (hF i) (hframe i) (hψ i) (hw i i).continuous (hwcomp i) (subset_univ _)
  have hsum : HasDerivAt (fun s ↦ ∑ i, ∫ x, (w i ∘ C.chart i) x *
      (ψ i (s,x) * J i (s,x))) (∑ i, D i) t := by
    exact HasDerivAt.fun_sum fun i _ ↦ hDi i
  have heq : (fun s ↦ ∑ i, ∫ x, (w i ∘ C.chart i) x *
      (ψ i (s,x) * J i (s,x))) =ᶠ[𝓝 t]
      (fun s ↦ ∫ p, backwardGaussian n t₀ (A.position (s,p) - y) s ∂(A.inducedArea s)) := by
    filter_upwards [hI.mem_nhds htI] with s hs
    have hp : Continuous (fun p ↦ A.position (s,p)) := by
      apply continuous_iff_continuousAt.mpr
      intro p
      obtain ⟨i,x,rfl⟩ := C.cover p
      apply (B.open_chart i).continuousAt_iff.mp
      exact (A.smooth_chart_position B hU hs.1 i).continuous.continuousAt
    have hcont : Continuous (fun p ↦ backwardGaussian n t₀ (A.position (s,p) - y) s) := by
      unfold backwardGaussian
      fun_prop
    have hglue := inducedMeasure_integral_eq_sum_chart C B.open_chart
      (fun p ↦ A.position (s,p)) (fun i ↦ (A.smooth_chart_position B hU hs.1 i).of_le (by simp))
      w hwc hwsub hwsum _ hcont
    change _ = ∫ p, backwardGaussian n t₀ (A.position (s,p) - y) s ∂(C.inducedMeasure (fun p ↦ A.position (s,p)))
    rw [hglue]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards with x
    have hf := ((hF i (s,x) ⟨hs,trivial⟩).contDiffAt
      ((hI.prod isOpen_univ).mem_nhds ⟨hs,trivial⟩)).differentiableAt (by norm_num)
    have he (j : Fin n) := spatial_derivative hf (e(n) j)
    have hdens : C.density (fun p ↦ A.position (s,p)) i x = J i (s,x) := by
      simp only [MaterialCoordinates.density, surfaceDensity, J, chartMetric]
      have hv : (fun j : Fin n ↦ fderiv ℝ (fun z ↦ F i (s,z)) x (e(n) j)) =
          (fun j : Fin n ↦ fderiv ℝ (F i) (s,x) (0,e(n) j)) := funext he
      change Real.sqrt (Matrix.gram ℝ (fun j : Fin n ↦ fderiv ℝ (fun z ↦ F i (s,z)) x (e(n) j))).det =
        Real.sqrt (Matrix.gram ℝ (fun j : Fin n ↦ fderiv ℝ (F i) (s,x) (0,e(n) j))).det
      rw [hv]
    rw [hdens]
    simp only [ψ, F, comp_apply]
    ring
  refine ⟨∑ i, D i, hsum.congr_of_eventuallyEq heq.symm, ?_⟩
  have hle (i : Fin B.count) (x : X(n)) : ff i x ≤ gg i x := by
    have h := A.gaussian_chart_pointwise_comparison B hU y ht ht₀ i x
      ((w i ∘ C.chart i) x) (hwpos i (C.chart i x))
    simpa only [ff, gg, F, ψ, J, Z, Q, V, C, Function.comp_def] using h
  have hfc (i : Fin B.count) : HasCompactSupport (ff i) := (hwcomp i).mul_right
  have hgc (i : Fin B.count) : HasCompactSupport (gg i) := (hwcomp i).mul_right
  have hnonpos := sum_integral_nonpos_of_pointwise_le volume ff gg
    (fun i ↦ (hcont i).1) (fun i ↦ (hcont i).2) hfc hgc hle hclosed
  simpa only [D, ff] using hnonpos
end
end LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow
