module

public import LeanGeometry.Geometry.Submanifold.Variation.MaterialVariation
public import LeanGeometry.GMT.MeanCurvatureFlow.GaussianRegularity
import Mathlib.Tactic
open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology
open LeanGeometry.Huisken1990 (dualTangent backwardGaussian)
open LeanGeometry.Ilmanen1995 (chartTangentDivergence chartMeanCurvatureVector)
namespace LeanGeometry.GMT.MeanCurvatureFlow
variable {ι X E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem inner_dual {v : ι → E} (hv : LinearIndependent ℝ v) (i j : ι) :
    ⟪dualTangent v i, v j⟫_ℝ = if i = j then 1 else 0 := by
  have hdet := (Matrix.posDef_gram_of_linearIndependent hv).det_pos
  have hm := congrFun (congrFun ((Matrix.gram ℝ v).nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet.ne')) i) j
  simpa [dualTangent, sum_inner, real_inner_smul_left, Matrix.mul_apply, Matrix.one_apply] using hm

private theorem tangent_proj_eq {v : ι → E}
    (hv : LinearIndependent ℝ v) (z : E) :
    (Submodule.span ℝ (range v)).starProjection z = ∑ i, ⟪dualTangent v i, z⟫_ℝ • v i := by
  let L := Submodule.span ℝ (range v)
  let p := ∑ i, ⟪dualTangent v i, z⟫_ℝ • v i
  have hmem : p ∈ L := L.sum_mem fun i _ ↦ L.smul_mem _ (Submodule.subset_span (mem_range_self i))
  have hExpand (j : ι) : ∑ i, ⟪v j, v i⟫_ℝ • dualTangent v i = v j := by
    have hdet := (Matrix.posDef_gram_of_linearIndependent hv).det_pos
    unfold dualTangent
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hCoord (k : ι) :
        (∑ i, ⟪v j, v i⟫_ℝ * (Matrix.gram ℝ v)⁻¹ i k) = if j = k then 1 else 0 := by
      have h := congrFun (congrFun ((Matrix.gram ℝ v).mul_nonsing_inv
        (isUnit_iff_ne_zero.mpr hdet.ne')) j) k
      simpa only [Matrix.mul_apply, Matrix.gram_apply, Matrix.one_apply] using h
    simp_rw [hCoord]
    simp
  have hPair (j : ι) : ⟪v j, p⟫_ℝ = ⟪v j, z⟫_ℝ := calc
    _ = ⟪∑ i, ⟪v j, v i⟫_ℝ • dualTangent v i, z⟫_ℝ := by
      simp only [p, inner_sum, real_inner_smul_right, sum_inner, real_inner_smul_left, mul_comm]
    _ = _ := congrArg (fun u : E ↦ ⟪u, z⟫_ℝ) (hExpand j)
  apply L.eq_starProjection_of_mem_orthogonal hmem
  rw [Submodule.mem_orthogonal']
  intro u hu
  have hker : range v ⊆ LinearMap.ker (innerSL ℝ (z - p)).toLinearMap := by
    rintro _ ⟨i, rfl⟩
    change ⟪z - p, v i⟫_ℝ = 0
    rw [real_inner_comm (v i) (z - p), inner_sub_right, hPair, sub_self]
  exact (Submodule.span_le.mpr hker) hu

/-- Orthogonal projection square completion with arbitrary material velocity. -/
public theorem gaussian_square_identity (L : Submodule ℝ E) (y V H : E) (c n d : ℝ)
    (hH : Lᗮ.starProjection V = H) :
    n * c - c * ⟪y,V⟫_ℝ - c ^ 2 * ‖y‖ ^ 2 + d =
    (d - c * ⟪L.starProjection y,V⟫_ℝ + c * n - c ^ 2 * ⟪L.starProjection y,y⟫_ℝ) +
      ⟪H, V + c • y⟫_ℝ - ‖H + c • Lᗮ.starProjection y‖ ^ 2 := by
  let Q := Lᗮ
  let P := L.starProjection
  have hQH : Q.starProjection H = H := Submodule.starProjection_eq_self_iff.mpr
    (hH ▸ Q.starProjection_apply_mem V)
  have hQV : Q.starProjection V = H := hH
  have hQy : Q.starProjection y = y - P y := L.starProjection_orthogonal_val y
  have hQHy : ⟪H,y⟫_ℝ = ⟪H,Q.starProjection y⟫_ℝ := by
    rw [← Q.inner_starProjection_left_eq_right H y, hQH]
  have hQHV : ⟪H,V⟫_ℝ = ‖H‖ ^ 2 := by
    calc
      _ = ⟪Q.starProjection H,V⟫_ℝ := by rw [hQH]
      _ = ⟪H,Q.starProjection V⟫_ℝ := Q.inner_starProjection_left_eq_right H V
      _ = _ := by rw [hQV, real_inner_self_eq_norm_sq]
  have hQVY : ⟪Q.starProjection y,V⟫_ℝ = ⟪Q.starProjection y,H⟫_ℝ := by
    calc
      _ = ⟪y,H⟫_ℝ := by rw [Q.inner_starProjection_left_eq_right, hQV]
      _ = ⟪Q.starProjection y,H⟫_ℝ := by
        exact (real_inner_comm y H).symm.trans (hQHy.trans (real_inner_comm H (Q.starProjection y)).symm)
  have hQyy : ⟪Q.starProjection y,y⟫_ℝ = ‖Q.starProjection y‖ ^ 2 := by
    have hQ := Q.inner_starProjection_left_eq_right y (Q.starProjection y)
    rw [Submodule.starProjection_eq_self_iff.mpr (Q.starProjection_apply_mem y)] at hQ
    rw [Q.inner_starProjection_left_eq_right, ← hQ, real_inner_self_eq_norm_sq]
  have h1 : ⟪P y,V⟫_ℝ + ⟪Q.starProjection y,H⟫_ℝ = ⟪y,V⟫_ℝ := by
    rw [← hQVY, hQy, inner_sub_left]
    ring
  have h2 : ⟪P y,y⟫_ℝ + ‖Q.starProjection y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← hQyy, hQy, inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  rw [inner_add_right, real_inner_smul_right, norm_add_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hQHV, hQHy]
  have hsym : ⟪Q.starProjection y,H⟫_ℝ = ⟪H,Q.starProjection y⟫_ℝ := real_inner_comm _ _
  rw [hsym] at h1
  dsimp only [P, Q] at h1 h2 ⊢
  linear_combination c * h1 + c ^ 2 * h2
omit [FiniteDimensional ℝ E] in
/-- Spatial differential of a centered Gaussian pulled back by an immersion. -/
public theorem gaussian_material_space_deriv {F : X → E} {x : X} (hF : DifferentiableAt ℝ F x)
    (n : ℕ) (t₀ t : ℝ) (y : E) (u : X) :
    fderiv ℝ (fun z ↦ backwardGaussian n t₀ (F z - y) t) x u =
      (-backwardGaussian n t₀ (F x - y) t / (2 * (t₀ - t))) *
        ⟪F x - y, fderiv ℝ F x u⟫_ℝ := by
  have h := (Huisken1990.hasFDerivAt_backwardGaussian_space n t₀ t (F x - y)).comp x
    (hF.hasFDerivAt.sub_const y)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul] using congrArg (fun L : X →L[ℝ] ℝ ↦ L u) h.fderiv


/-- Product rule for the Gaussian material vector field in a tangent frame. -/
public theorem gaussian_divergence_expansion (F V : X → E) (φ : X → ℝ) (e : ι → X)
    (c : ℝ) (y : E) (x : X) (hF : DifferentiableAt ℝ F x)
    (hV : DifferentiableAt ℝ V x) (hφ : DifferentiableAt ℝ φ x)
    (hframe : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i)))
    (hgrad : ∀ i, fderiv ℝ φ x (e i) = -c * φ x * ⟪F x - y, fderiv ℝ F x (e i)⟫_ℝ) :
    let L := Submodule.span ℝ (range fun i ↦ fderiv ℝ F x (e i))
    chartTangentDivergence F e (fun z ↦ φ z • (V z + c • (F z - y))) x =
      φ x * (chartTangentDivergence F e V x - c * ⟪L.starProjection (F x-y), V x⟫_ℝ +
        c * (Fintype.card ι : ℝ) - c^2 * ⟪L.starProjection (F x-y), F x-y⟫_ℝ) := by
  let v : ι → E := fun i ↦ fderiv ℝ F x (e i)
  let L := Submodule.span ℝ (range v)
  let w := F x - y
  have hp (z : E) : ⟪L.starProjection w,z⟫_ℝ =
      ∑ i, ⟪dualTangent v i,z⟫_ℝ * ⟪w,v i⟫_ℝ := by
    rw [L.inner_starProjection_left_eq_right, tangent_proj_eq hframe z]
    simp only [inner_sum, real_inner_smul_right, mul_comm, v]
  have hdiag (i : ι) : ⟪dualTangent v i,v i⟫_ℝ = 1 := by
    simpa using inner_dual hframe i i
  have hV' : DifferentiableAt ℝ (fun z ↦ V z + c • (F z - y)) x :=
    hV.add (hF.sub_const y |>.const_smul c)
  have hderivV : fderiv ℝ (fun z ↦ V z + c • (F z-y)) x =
      fderiv ℝ V x + c • fderiv ℝ F x := by
    change fderiv ℝ (V + c • (fun z ↦ F z - y)) x = _
    rw [fderiv_add hV ((hF.sub_const y).const_smul c), fderiv_const_smul (hF.sub_const y) c,
      fderiv_sub_const]
  have hderiv : fderiv ℝ (fun z ↦ φ z • (V z + c • (F z-y))) x =
      φ x • (fderiv ℝ V x + c • fderiv ℝ F x) +
        (fderiv ℝ φ x).smulRight (V x + c • w) := by
    rw [show (fun z ↦ φ z • (V z + c • (F z-y))) =
        φ • (fun z ↦ V z + c • (F z-y)) from rfl, fderiv_smul hφ hV', hderivV]
  have heach (i : ι) :
      ⟪dualTangent v i, fderiv ℝ (fun z ↦ φ z • (V z + c • (F z-y))) x (e i)⟫_ℝ =
      φ x * (⟪dualTangent v i, fderiv ℝ V x (e i)⟫_ℝ -
        c * (⟪dualTangent v i, V x⟫_ℝ * ⟪w,v i⟫_ℝ) + c -
        c^2 * (⟪dualTangent v i,w⟫_ℝ * ⟪w,v i⟫_ℝ)) := by
    rw [hderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      inner_add_right, real_inner_smul_right, hgrad]
    rw [show ⟪dualTangent v i, fderiv ℝ F x (e i)⟫_ℝ = 1 from hdiag i]
    ring
  change (∑ i, ⟪dualTangent v i, fderiv ℝ (fun z ↦ φ z • (V z + c • (F z-y))) x (e i)⟫_ℝ) = _
  simp_rw [heach]
  rw [hp (V x), hp w]
  simp only [chartTangentDivergence]
  rw [← Finset.mul_sum]
  congr 1
  have hc : (Fintype.card ι : ℝ) = ∑ _ : ι, (1 : ℝ) := by simp
  rw [hc]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Pointwise transport and square completion for a material Gaussian profile. -/
public theorem gaussian_point_identity (F V : X → E) (φ : X → ℝ) (e : ι → X)
    (c : ℝ) (y : E) (x : X) (hF : DifferentiableAt ℝ F x)
    (hV : DifferentiableAt ℝ V x) (hφ : DifferentiableAt ℝ φ x)
    (hframe : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i)))
    (hgrad : ∀ i, fderiv ℝ φ x (e i) = -c * φ x * ⟪F x - y, fderiv ℝ F x (e i)⟫_ℝ)
    (H : E) (hH : (Submodule.span ℝ (range fun i ↦ fderiv ℝ F x (e i)))ᗮ.starProjection (V x) = H) :
    let L := Submodule.span ℝ (range fun i ↦ fderiv ℝ F x (e i))
    φ x * ((Fintype.card ι : ℝ) * c - c * ⟪F x - y,V x⟫_ℝ -
      c ^ 2 * ‖F x - y‖ ^ 2 + chartTangentDivergence F e V x) =
    chartTangentDivergence F e (fun z ↦ φ z • (V z + c • (F z-y))) x +
      ⟪H, φ x • (V x + c • (F x-y))⟫_ℝ -
        φ x * ‖H + c • Lᗮ.starProjection (F x - y)‖ ^ 2 := by
  dsimp only
  rw [gaussian_divergence_expansion F V φ e c y x hF hV hφ hframe hgrad,
    real_inner_smul_right]
  have h := gaussian_square_identity (Submodule.span ℝ (range fun i ↦ fderiv ℝ F x (e i)))
    (F x-y) (V x) H c (Fintype.card ι) (chartTangentDivergence F e V x) hH
  rw [h]
  ring

/-- The centered backward Gaussian transport splits into a material divergence
and the nonnegative squared shrinker defect. -/
public theorem centered_gaussian_point_identity (F V : X → E) (e : ι → X)
    (t₀ t : ℝ) (y : E) (x : X) (hF : DifferentiableAt ℝ F x)
    (hV : DifferentiableAt ℝ V x)
    (hframe : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i)))
    (H : E) (hH : (Submodule.span ℝ (range fun i ↦ fderiv ℝ F x (e i)))ᗮ.starProjection (V x) = H) :
    let L := Submodule.span ℝ (range fun i ↦ fderiv ℝ F x (e i))
    let c := (2 * (t₀ - t))⁻¹
    let ρ := fun z ↦ backwardGaussian (Fintype.card ι) t₀ (F z - y) t
    ρ x * ((Fintype.card ι : ℝ) / (2 * (t₀-t)) - ⟪F x-y,V x⟫_ℝ / (2 * (t₀-t)) -
      ‖F x-y‖ ^ 2 / (4 * (t₀-t)^2) + chartTangentDivergence F e V x) =
    chartTangentDivergence F e (fun z ↦ ρ z • (V z + c • (F z-y))) x +
      ⟪H, ρ x • (V x + c • (F x-y))⟫_ℝ - ρ x * ‖H + c • Lᗮ.starProjection (F x-y)‖ ^ 2 := by
  dsimp only
  let ρ : X → ℝ := fun z ↦ backwardGaussian (Fintype.card ι) t₀ (F z - y) t
  let c : ℝ := (2 * (t₀-t))⁻¹
  have hρ : DifferentiableAt ℝ ρ x := by
    change DifferentiableAt ℝ ((fun w ↦ backwardGaussian (Fintype.card ι) t₀ w t) ∘ (fun z ↦ F z-y)) x
    exact ((LeanGeometry.Huisken1990.hasFDerivAt_backwardGaussian_space _ t₀ t (F x-y)).comp x
      (hF.hasFDerivAt.sub_const y)).differentiableAt
  have hgrad (i : ι) : fderiv ℝ ρ x (e i) = -c * ρ x * ⟪F x-y,fderiv ℝ F x (e i)⟫_ℝ := by
    rw [gaussian_material_space_deriv hF]
    dsimp [c, ρ]
    ring
  have h := gaussian_point_identity F V ρ e c y x hF hV hρ hframe hgrad H hH
  dsimp only at h
  have hc : c ^ 2 = (4 * (t₀-t)^2)⁻¹ := by
    dsimp [c]
    rw [inv_pow]
    congr 1
    ring
  have heq : (Fintype.card ι : ℝ) / (2 * (t₀-t)) - ⟪F x-y,V x⟫_ℝ / (2*(t₀-t)) -
      ‖F x-y‖^2 / (4*(t₀-t)^2) =
      (Fintype.card ι : ℝ)*c - c*⟪F x-y,V x⟫_ℝ - c^2*‖F x-y‖^2 := by
    rw [hc]
    dsimp [c]
    ring
  change ρ x * (_ + _) = _
  rw [heq]
  exact h

end LeanGeometry.GMT.MeanCurvatureFlow
