module

public import LeanGeometry.Geometry.Kahler.ProductSlice
public import LeanGeometry.Geometry.Kahler.ConeGradient
import LeanGeometry.Geometry.Kahler.HorizontalCoordinateRate
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue

/-! # Gaussian potential on the Euclidean factor of a Kähler product

If the gradient of a function projects to the radial field of rate `a`,
the function is the sum of the centered Gaussian potential of scale `a`
and its restriction to the zero slice. The product metric determines
the derivative along every straight line through the zero slice.
-/

public section
namespace LeanGeometry.Kahler.IsHolomorphicProduct

open KAWA Complex Matrix Filter
open scoped Manifold ContDiff Topology ComplexOrder

local notation "V(" n ")" => (Fin n → ℂ)
variable {n m d : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
  [ChartedSpace V(n) X] [ChartedSpace V(m) N]
  {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
  {σ : Fin n ≃ Fin d ⊕ Fin m} {φ : X ≃ₜ V(d) × N}

private theorem fderiv_product_bijective (h : IsHolomorphicProduct w b σ φ)
    (hw : IsPositiveForm w) (e : Chart n X) (g : Chart m N) {z : V(n)}
    (hz : z ∈ e.val.target) (hg : (φ (e.val.symm z)).2 ∈ g.val.source) :
    Function.Bijective (fderiv ℂ (productCoordinates σ φ e g) z).toLinearMap := by
  have hj := (hw.posDef e hz).det_pos.ne'
  rw [(h e g z hz hg).2, det_mul] at hj
  have hu := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hj)))
  have hi : Function.Injective (fderiv ℂ (productCoordinates σ φ e g) z).toLinearMap := by
    intro u v huv
    exact hu (by rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]; exact huv)
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

private theorem fst_chart (h : IsHolomorphicProduct w b σ φ)
    (e : Chart n X) (g : Chart m N) {z : V(n)} (hz : z ∈ e.val.target)
    (hg : (φ (e.val.symm z)).2 ∈ g.val.source) :
    let Z := fun y ↦ (φ (e.val.symm y)).1
    let F := productCoordinates σ φ e g
    ContDiffAt ℂ ω Z z ∧
      ∀ u, fderiv ℂ Z z u = fun i ↦ fderiv ℂ F z u (σ.symm (.inl i)) := by
  intro Z F
  let P : V(n) →L[ℂ] V(d) := ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (σ.symm (.inl i))
  have he : Z = P ∘ F := by
    funext y i
    change Z y i = F y (σ.symm (.inl i))
    simp only [F, productCoordinates, Equiv.apply_symm_apply, Sum.elim_inl, Z]
  have hF := (h e g z hz hg).1
  rw [he]
  refine ⟨P.contDiff.contDiffAt.comp z hF, fun u ↦ ?_⟩
  rw [(P.hasFDerivAt.comp z (hF.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

private theorem horizontal_pairing (B : Matrix (Fin m) (Fin m) ℂ)
    (σ : Fin n ≃ Fin d ⊕ Fin m) (v : V(d)) (u : V(n)) :
    star (fun i ↦ Sum.elim v (0 : V(m)) (σ i)) ⬝ᵥ (productMatrix σ B *ᵥ u) =
      (2 : ℝ)⁻¹ • (star v ⬝ᵥ (fun i ↦ u (σ.symm (.inl i)))) := by
  rw [← dotProduct_smul, ← one_mulVec (fun i ↦ u (σ.symm (.inl i))), ← smul_mulVec,
    dot_mulVec_eq_sum_sum, dot_mulVec_eq_sum_sum, ← Equiv.sum_comp σ.symm]
  conv_lhs => arg 2; ext j; rw [← Equiv.sum_comp σ.symm]
  simp only [Fintype.sum_sum_type, productMatrix, submatrix_apply, Equiv.apply_symm_apply,
    Sum.elim_inl, Pi.zero_apply, Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Pi.star_apply,
    star_zero]

private theorem exists_radial_deriv (h : IsHolomorphicProduct w b σ φ)
    (hw : IsPositiveForm w) (v : V(d)) (y : N) (t : ℝ) (e : Chart n X) (g : Chart m N)
    (he : φ.symm (t • v, y) ∈ e.val.source) (hy : y ∈ g.val.source) :
    let R := fun s : ℝ ↦ e.val (φ.symm (s • v, y))
    ∃ u, HasDerivAt R u t ∧ fderiv ℂ (productCoordinates σ φ e g) (R t) u =
      fun i ↦ Sum.elim v (0 : V(m)) (σ i) := by
  intro R
  let F := productCoordinates σ φ e g
  let W := fun i ↦ Sum.elim v (0 : V(m)) (σ i)
  let C := fun i ↦ Sum.elim (0 : V(d)) (g.val y) (σ i)
  have hc : Continuous (fun s : ℝ ↦ φ.symm (s • v, y)) :=
    φ.symm.continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const)
  have hR : ContinuousAt R t :=
    (e.val.continuousAt he).comp (f := fun s : ℝ ↦ φ.symm (s • v, y)) hc.continuousAt
  have hz : R t ∈ e.val.target := e.val.map_source he
  have hg : (φ (e.val.symm (R t))).2 ∈ g.val.source := by
    unfold R
    rw [e.val.left_inv he, φ.apply_symm_apply]
    exact hy
  have hcomp : F ∘ R =ᶠ[𝓝 t] (fun s : ℝ ↦ s • W + C) := by
    filter_upwards [hc.continuousAt.eventually (e.val.open_source.eventually_mem he)] with s hs
    funext i
    simp only [F, Function.comp_apply, productCoordinates, R, e.val.left_inv hs,
      φ.apply_symm_apply, Pi.add_apply, Pi.smul_apply, W, C]
    cases σ i <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.zero_apply,
      add_zero, smul_zero, zero_add]
  let L := (LinearEquiv.ofBijective (fderiv ℂ F (R t)).toLinearMap
    (h.fderiv_product_bijective hw e g hz hg)).toContinuousLinearEquiv
  have hF := ((h e g (R t) hz hg).1.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  have hline : HasDerivAt (fun s : ℝ ↦ s • W + C) W t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const W).add_const C
  have hd := hF.of_comp_of_leftInverse (f'symm := L.symm.toContinuousLinearMap.restrictScalars ℝ)
    hR hline.hasFDerivAt hcomp L.symm_apply_apply
  refine ⟨L.symm W, hd.hasDerivAt.congr_deriv ?_, L.apply_symm_apply W⟩
  change L.symm ((1 : ℝ) • W) = L.symm W
  rw [one_smul]

variable [IsManifold 𝓘(ℂ, V(n)) ω X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

private theorem horizontal_fderiv (h : IsHolomorphicProduct w b σ φ)
    (hw : IsPositiveForm w) (f : FunR) (e : Chart n X) (g : Chart m N) {z : V(n)}
    (hz : z ∈ e.val.target) (hg : (φ (e.val.symm z)).2 ∈ g.val.source)
    (u : V(n)) (v : V(d))
    (hu : fderiv ℂ (productCoordinates σ φ e g) z u =
      fun i ↦ Sum.elim v (0 : V(m)) (σ i)) :
    fderiv ℝ (f ∘ e.val.symm) z u =
      (star v ⬝ᵥ fderiv ℂ (fun y ↦ (φ (e.val.symm y)).1) z (hw.chartGradient f e z)).re := by
  let F := productCoordinates σ φ e g
  let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
  have hJ (x : V(n)) : J *ᵥ x = fderiv ℂ F z x := LinearMap.toMatrix'_mulVec _ _
  rw [← hw.chartGradient_pairing f e hz, metricMatrix_eval w e hz, mulVec_smul,
    dotProduct_smul, smul_eq_mul, I_mul_im,
    ← star_hermitian_pairing (metricMatrix_isHermitian w e hz) u (hw.chartGradient f e z),
    Complex.star_def, conj_re, (h e g z hz hg).2, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec (star u) Jᴴ, ← star_mulVec, hJ, hJ, hu, horizontal_pairing,
    (h.fst_chart e g hz hg).2, Complex.smul_re, smul_eq_mul]
  ring

private theorem hasDerivAt_radial (h : IsHolomorphicProduct w b σ φ)
    (hw : IsPositiveForm w) (f : FunR) (a : ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (fun q ↦ (φ (e.val.symm q)).1) z (hw.chartGradient f e z) =
        (a : ℂ) • (φ (e.val.symm z)).1) (v : V(d)) (y : N) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (φ.symm (s • v, y))) (a * t * ∑ i, ‖v i‖ ^ 2) t := by
  let e := achart V(n) (φ.symm (t • v, y))
  let g := achart V(m) y
  have he : φ.symm (t • v, y) ∈ e.val.source := mem_chart_source _ _
  have hy : y ∈ g.val.source := mem_chart_source _ _
  let R := fun s : ℝ ↦ e.val (φ.symm (s • v, y))
  have hz : R t ∈ e.val.target := e.val.map_source he
  have hφ : φ (e.val.symm (R t)) = (t • v, y) := by
    unfold R
    rw [e.val.left_inv he, φ.apply_symm_apply]
  have hg : (φ (e.val.symm (R t))).2 ∈ g.val.source := by rwa [hφ]
  obtain ⟨u, hd, hu⟩ := h.exists_radial_deriv hw v y t e g he hy
  have hf := ((smooth_in_chart f e hz).differentiableAt (by simp)).hasFDerivAt
  refine ((hf.comp_hasDerivAt t hd).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [h.horizontal_fderiv hw f e g hz hg u v hu, hRate e _ hz, hφ,
      dotProduct_smul, smul_eq_mul, re_ofReal_mul]
    change a * (star v ⬝ᵥ (t • v)).re = _
    rw [dotProduct_smul, Complex.smul_re, smul_eq_mul, ← mul_assoc, dotProduct_comm,
      dotProduct, Complex.re_sum]
    simp only [Pi.star_apply, Complex.star_def, mul_conj, ofReal_re, normSq_eq_norm_sq]
  · have hc : Continuous (fun s : ℝ ↦ φ.symm (s • v, y)) :=
      φ.symm.continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const)
    filter_upwards [hc.continuousAt.eventually (e.val.open_source.eventually_mem he)] with s hs
    exact congrArg f (e.val.left_inv hs).symm

/-- A radial first component of the gradient forces the potential to split
off a centered Gaussian with the same rate. No curvature condition or
compactness of the second factor is required. -/
theorem potential_eq_gaussian_add_slice_of_rate (h : IsHolomorphicProduct w b σ φ)
    (hw : IsPositiveForm w) (f : FunR) (a : ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (fun q ↦ (φ (e.val.symm q)).1) z (hw.chartGradient f e z) =
        (a : ℂ) • (φ (e.val.symm z)).1) (x : X) :
    f x = (a / 2) * ∑ i, ‖(φ x).1 i‖ ^ 2 + f (slice φ 0 (φ x).2) := by
  let v := (φ x).1
  let y := (φ x).2
  let S := ∑ i, ‖v i‖ ^ 2
  let H := fun t : ℝ ↦ f (φ.symm (t • v, y)) - (a / 2) * S * t ^ 2
  have hd (t : ℝ) : HasDerivAt H 0 t := by
    have hq := ((hasDerivAt_id' t).pow 2).const_mul (a / 2 * S)
    refine ((h.hasDerivAt_radial hw f a hRate v y t).sub hq).congr_deriv ?_
    change a * t * S - _ = 0
    ring
  have hh := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ (hd t).deriv) 1 0
  simp only [H, v, y, S, one_smul, Prod.mk.eta, φ.symm_apply_apply, one_pow, mul_one,
    zero_smul, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hh
  exact sub_eq_iff_eq_add'.mp hh

/-- In a holomorphic product the projected-gradient identity on the
rescaled potential already fixes the center and rate of the Gaussian.
The first projection is automatically a holomorphic submersion. -/
theorem potential_eq_gaussian_add_slice_of_projected_gradient
    (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w) (f G p : FunR) (a : ℝ)
    (hG : ∀ x, 2 * G x = a * ∑ i, ‖(φ x).1 i‖ ^ 2)
    (hp : ∀ x, 2 * p x = ∑ i, ‖(φ x).1 i‖ ^ 2)
    (hgrad : ∀ (e : Chart n X) z, z ∈ e.val.target →
      hw.chartGradient G e z =
        ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ hw.chartGradient f e z)
    (x : X) :
    f x = (a / 2) * ∑ i, ‖(φ x).1 i‖ ^ 2 + f (slice φ 0 (φ x).2) := by
  refine h.potential_eq_gaussian_add_slice_of_rate hw f a ?_ x
  let Z := fun y ↦ (φ y).1
  have hhol (e : Chart n X) (z : V(n)) (hz : z ∈ e.val.target) :
      ContDiffAt ℂ ω (Z ∘ e.val.symm) z := by
    let g := achart V(m) (φ (e.val.symm z)).2
    exact (h.fst_chart e g hz (mem_chart_source _ _)).1
  intro e z hz
  apply hw.fderiv_chartGradient_eq_smul_of_projected_gradient f G p Z a hhol hG hp e hz
    (hgrad e z hz)
  let g := achart V(m) (φ (e.val.symm z)).2
  have hg : (φ (e.val.symm z)).2 ∈ g.val.source := mem_chart_source _ _
  obtain ⟨u, hu⟩ := (h.fderiv_product_bijective hw e g hz hg).surjective
    (fun i ↦ Sum.elim (Z (e.val.symm z)) (0 : V(m)) (σ i))
  refine ⟨u, (h.fst_chart e g hz hg).2 u |>.trans ?_⟩
  funext i
  exact (congrFun hu (σ.symm (.inl i))).trans (by rw [Equiv.apply_symm_apply]; rfl)

end LeanGeometry.Kahler.IsHolomorphicProduct
