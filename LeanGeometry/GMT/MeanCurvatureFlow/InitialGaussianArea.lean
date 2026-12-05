module

public import LeanGeometry.GMT.MeanCurvatureFlow.CompactTimeIntegral
public import LeanGeometry.GMT.MeanCurvatureFlow.GeneralInitialFlow
public import LeanGeometry.Huisken1990.MeasureComparison
public import LeanGeometry.GMT.MeanCurvatureFlow.MaterialAreaContinuity
public import LeanGeometry.MeanCurvatureFlow.Gaussian

open Set Filter Function Topology MeasureTheory
open scoped Topology
open LeanGeometry.Huisken1990 LeanGeometry.GMT.MeanCurvatureFlow

namespace LeanGeometry.GMT.MeanCurvatureFlow

noncomputable section
variable {m n : ℕ} {P E : Type*} [TopologicalSpace P] [CompactSpace P]
  [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "X" => Fin n → ℝ

/-- Jointly continuous first-order spatial geometry makes the actual moving
induced Gaussian area continuous on any time set before the pole. -/
public theorem inducedGaussianArea_continuousOn (C : MaterialCoordinates m n P) (ho : ∀ i, IsOpenEmbedding (C.chart i))
    (S : Set ℝ) (t₀ a : ℝ) (ha : a ∈ S) (hS : S ⊆ Iio t₀) (y : E) (F : ℝ × P → E)
    (hF : ContinuousOn F (S ×ˢ univ))
    (hFs : ∀ t ∈ S, ∀ i, ContDiff ℝ 1 ((fun p ↦ F (t,p)) ∘ C.chart i))
    (hRi : ∀ i x, Injective (fderiv ℝ ((fun p ↦ F (a,p)) ∘ C.chart i) x))
    (hFD : ∀ i, ContinuousOn (fun z : ℝ × X ↦
      fderiv ℝ ((fun p ↦ F (z.1,p)) ∘ C.chart i) z.2) (S ×ˢ univ)) :
    ContinuousOn (fun t ↦ ∫ p, backwardGaussian n t₀ (F (t,p)-y) t ∂(C.inducedMeasure (fun p ↦ F (t,p)))) S := by
  let R : P → E := fun p ↦ F (a,p)
  have hR : ∀ i, ContDiff ℝ 1 (R ∘ C.chart i) := hFs a ha
  have hRpos (i) (x : X) : 0 < C.density R i x :=
    C.density_pos_of_injective R i x (hRi i x)
  let μ := C.inducedMeasure R
  let : IsFiniteMeasure μ := C.finite_inducedMeasure ho R hR
  have htau : ContinuousOn (fun z : ℝ × P => t₀-z.1) (S ×ˢ univ) :=
    continuousOn_const.sub continuous_fst.continuousOn
  have htaupos (z : ℝ × P) (hz : z ∈ S ×ˢ univ) : 0 < t₀-z.1 := sub_pos.mpr (hS hz.1)
  have hker : ContinuousOn (fun z : ℝ × P ↦ backwardGaussian n t₀ (F z-y) z.1) (S ×ˢ univ) := by
    dsimp only [backwardGaussian]
    apply ContinuousOn.mul
    · apply (continuousOn_const.mul htau).rpow_const
      exact fun z hz => Or.inl (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') (htaupos z hz).ne')
    · apply ContinuousOn.rexp
      exact (((hF.sub continuousOn_const).norm.pow 2).neg.div (continuousOn_const.mul htau)
        (fun z hz => mul_ne_zero (by norm_num) (htaupos z hz).ne'))
  let f (z : ℝ × P) := C.areaRatio (fun p ↦ F (z.1,p)) R z.2 * backwardGaussian n t₀ (F z-y) z.1
  have hRatio := C.areaRatio_continuousOn_of_joint_spatial_fderiv S ho F R hFs hFD hR hRi
  have hf : ContinuousOn f (S ×ˢ univ) := hRatio.mul hker
  have hi := continuousOn_integral_compact μ hf
  apply hi.congr
  intro t ht
  exact (C.integral_inducedMeasure_eq_areaRatio (fun p ↦ F (t,p)) R (hFs t ht) hR hRpos
    (fun p ↦ backwardGaussian n t₀ (F (t,p)-y) t))

open scoped Manifold ContDiff
local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)

/-- The Gaussian area of a genuine half-open smooth flow is continuous up
to the initial time. The inducing measure is that of the actual slice. -/
public theorem GeneralInitialFlow.gaussianArea_continuousOn
    {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [MeasurableSpace P] [BorelSpace P] [ChartedSpace V(n) P]
    [IsManifold 𝓘(ℝ, V(n)) ∞ P] {a b : ℝ}
    (A : GeneralInitialFlow n P a b) (hab : a < b) (y : V(n+1)) :
    ContinuousOn (fun t ↦ ∫ p, backwardGaussian n b (A.position (t,p)-y) t
      ∂(A.inducedArea t)) (Ico a b) := by
  let B := classicalMaterialCover n P
  have ha : a ∈ Ico a b := ⟨le_rfl,hab⟩
  have h := inducedGaussianArea_continuousOn B.coords B.open_chart (Ico a b) b a ha
    (fun _ ht ↦ ht.2) y A.position A.position_continuous
    (fun _ ht i ↦ (A.smooth_chart_position_on B ht i).of_le (by simp))
    (A.chart_position_fderiv_injective_on B ha)
    (A.chart_differential_continuous_cover B)
  exact h

/-- The actual initial Gaussian area is the right limit of the Gaussian
areas of the flow, without any flow equation to the left of `a`. -/
public theorem GeneralInitialFlow.tendsto_gaussianArea_initial
    {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [MeasurableSpace P] [BorelSpace P] [ChartedSpace V(n) P]
    [IsManifold 𝓘(ℝ, V(n)) ∞ P] {a b : ℝ}
    (A : GeneralInitialFlow n P a b) (hab : a < b) (y : V(n+1)) :
    Tendsto (fun t ↦ ∫ p, backwardGaussian n b (A.position (t,p)-y) t
      ∂(A.inducedArea t)) (𝓝[>] a)
      (𝓝 (∫ p, backwardGaussian n b (A.position (a,p)-y) a ∂(A.inducedArea a))) := by
  have h := A.gaussianArea_continuousOn hab y a (show a ∈ Ico a b from ⟨le_rfl,hab⟩)
  apply h.mono_left
  apply le_inf nhdsWithin_le_nhds
  apply le_principal_iff.mpr
  filter_upwards [Ioo_mem_nhdsGT hab] with x hx
  exact ⟨hx.1.le,hx.2⟩

end
end LeanGeometry.GMT.MeanCurvatureFlow
