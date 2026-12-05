module

public import LeanGeometry.GMT.MeanCurvatureFlow.GeneralFlowCharts
public import LeanGeometry.GMT.MeanCurvatureFlow.GaussianTransport
namespace LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow
open Set Filter Function Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace
open LeanGeometry.Huisken1990 LeanGeometry.Ilmanen1995
noncomputable section
local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "X(" n ")" => (Fin n → ℝ)
local notation "e(" n ")" => (fun i : Fin n ↦ (Pi.single i (1 : ℝ) : X(n)))
variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P]
  [IsManifold 𝓘(ℝ, V(n)) ∞ P] [MeasurableSpace P] {U : Set ℝ}

/-! Pointwise comparison for the actual material charts of a smooth flow. -/
/-- The weighted material transport is bounded by the closed first-variation
integrand, since the Gaussian shrinker defect is nonnegative. -/
public theorem gaussian_chart_pointwise_comparison (A : GeneralSmoothFlow n P U)
    (B : SmoothMaterialCover n P) (hU : IsOpen U) (y : V(n+1)) {t₀ t : ℝ}
    (ht : t ∈ U) (ht₀ : t < t₀) (i : Fin B.count) (x : X(n)) (χ : ℝ) (hχ : 0 ≤ χ) :
    let C := B.coords
    let F := fun z : ℝ × X(n) ↦ A.position (z.1,C.chart i z.2)
    let Ft := fun x ↦ F (t,x)
    let Vt := fun x ↦ fderiv ℝ F (t,x) (1,0)
    let ψ := fun z : ℝ × X(n) ↦ backwardGaussian n t₀ (F z - y) z.1
    let Z := fun x ↦ ψ (t,x) • (deriv (fun s ↦ A.position (s,C.chart i x)) t +
      (2 * (t₀-t))⁻¹ • (Ft x-y))
    let J := Real.sqrt (chartMetric F e(n) (t,x)).det
    χ * ((fderiv ℝ ψ (t,x) (1,0) + ψ (t,x) * chartTangentDivergence Ft e(n) Vt x) * J) ≤
      χ * (C.density (fun p ↦ A.position (t,p)) i x *
        (chartTangentDivergence Ft e(n) Z x + ⟪chartMeanCurvatureVector Ft e(n) x, Z x⟫_ℝ)) := by
  dsimp only
  let C := B.coords
  let F := fun z : ℝ × X(n) ↦ A.position (z.1,C.chart i z.2)
  let Ft := fun x ↦ F (t,x)
  let Vt := fun x ↦ fderiv ℝ F (t,x) (1,0)
  let ψ := fun z : ℝ × X(n) ↦ backwardGaussian n t₀ (F z - y) z.1
  let Z := fun x ↦ ψ (t,x) • (deriv (fun s ↦ A.position (s,C.chart i x)) t +
    (2 * (t₀-t))⁻¹ • (Ft x-y))
  let J := Real.sqrt (chartMetric F e(n) (t,x)).det
  change χ * ((fderiv ℝ ψ (t,x) (1,0) + ψ (t,x) * chartTangentDivergence Ft e(n) Vt x) * J) ≤
      χ * (C.density (fun p ↦ A.position (t,p)) i x *
        (chartTangentDivergence Ft e(n) Z x + ⟪chartMeanCurvatureVector Ft e(n) x, Z x⟫_ℝ))
  have hFt : DifferentiableAt ℝ Ft x :=
    ((A.smooth_chart_position B hU ht i).differentiable (by simp) x)
  have hVt : DifferentiableAt ℝ Vt x := by
    have heq : Vt = fun x ↦ deriv (fun s ↦ A.position (s,C.chart i x)) t :=
      funext fun x ↦ (A.material_velocity_eq B hU ht i x).symm
    rw [heq]
    exact (A.smooth_chart_velocity B hU ht i).differentiable (by norm_num) x
  have hframe := A.chart_tangent_linearIndependent B hU ht i x
  have hH := A.normal_velocity_chart B ht i x
  rw [A.material_velocity_eq B hU ht i x] at hH
  have hp := centered_gaussian_point_identity Ft Vt e(n) t₀ t y x hFt hVt hframe
    (chartMeanCurvatureVector Ft e(n) x) hH
  have hVeq : (fun z ↦ fderiv ℝ F (t,z) (1,0)) =
      (fun z ↦ deriv (fun s ↦ A.position (s,C.chart i z)) t) :=
    funext fun z ↦ (A.material_velocity_eq B hU ht i z).symm
  have hZ : (fun z ↦ backwardGaussian (Fintype.card (Fin n)) t₀ (Ft z-y) t •
      (Vt z + (2*(t₀-t))⁻¹ • (Ft z-y))) = Z := by
    funext z
    simp only [Fintype.card_fin, Z, ψ]
    have hv := congrFun hVeq z
    change Vt z = _ at hv
    rw [← hv]
  simp only [Fintype.card_fin] at hp hZ
  have hz' := congrFun hZ x
  rw [hZ] at hp
  change backwardGaussian n t₀ (Ft x-y) t • (Vt x + (2 * (t₀-t))⁻¹ • (Ft x-y)) = Z x at hz'
  rw [hz'] at hp
  let I := U ∩ Iio t₀
  have hI : IsOpen I := hU.inter isOpen_Iio
  have hFs : ContDiffOn ℝ 1 F (I ×ˢ univ) := by
    exact ((A.chart_position_contDiffOn B hU i).of_le (by norm_num)).mono (Set.prod_mono inter_subset_left (Subset.rfl))
  have htime := fderiv_centeredBackwardGaussian_time n t₀ y (hI.prod isOpen_univ) hFs
    (fun _ hz ↦ hz.1.2) (show (t,x) ∈ I ×ˢ univ from ⟨⟨ht,ht₀⟩,trivial⟩)
  change fderiv ℝ ψ (t,x) (1,0) = _ at htime
  have hdens : C.density (fun p ↦ A.position (t,p)) i x = J := by
    simp only [MaterialCoordinates.density, surfaceDensity, J, chartMetric]
    have he (j : Fin n) := A.material_spatial_fderiv B hU ht i x (e(n) j)
    have hv : (fun j : Fin n ↦ fderiv ℝ Ft x (e(n) j)) =
        (fun j : Fin n ↦ fderiv ℝ F (t,x) (0,e(n) j)) := funext he
    change Real.sqrt (Matrix.gram ℝ (fun j : Fin n ↦ fderiv ℝ Ft x (e(n) j))).det =
      Real.sqrt (Matrix.gram ℝ (fun j : Fin n ↦ fderiv ℝ F (t,x) (0,e(n) j))).det
    rw [hv]
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have hρ : 0 ≤ ψ (t,x) := (backwardGaussian_pos n ht₀ _).le
  have hsquare : 0 ≤ χ * J * (ψ (t,x) *
      ‖chartMeanCurvatureVector Ft e(n) x + (2*(t₀-t))⁻¹ •
        (Submodule.span ℝ (range fun i ↦ fderiv ℝ Ft x (e(n) i)))ᗮ.starProjection (Ft x-y)‖^2) :=
    mul_nonneg (mul_nonneg hχ hJ) (mul_nonneg hρ (sq_nonneg _))
  rw [hdens, htime]
  change χ * ((ψ (t,x) * _ + ψ (t,x) * _) * J) ≤ _
  have hp' := hp
  change ψ (t,x) * _ = _ at hp'
  have hmul := congrArg (fun z : ℝ ↦ χ * J * z) hp'
  have heq : χ * ((ψ (t,x) * ((n : ℝ) / (2*(t₀-t)) - ⟪Ft x-y,Vt x⟫_ℝ / (2*(t₀-t)) -
      ‖Ft x-y‖^2 / (4*(t₀-t)^2)) + ψ (t,x) * chartTangentDivergence Ft e(n) Vt x) * J) =
      χ * (J * (chartTangentDivergence Ft e(n) Z x + ⟪chartMeanCurvatureVector Ft e(n) x,Z x⟫_ℝ)) -
      χ * J * (ψ (t,x) * ‖chartMeanCurvatureVector Ft e(n) x + (2*(t₀-t))⁻¹ •
        (Submodule.span ℝ (range fun i ↦ fderiv ℝ Ft x (e(n) i)))ᗮ.starProjection (Ft x-y)‖^2) := by
    change χ * J * _ = χ * J * _ at hmul
    linear_combination hmul
  rw [heq]
  exact sub_le_self _ hsquare
end
end LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow
