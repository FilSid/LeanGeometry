module

public import LeanGeometry.Huisken1990.Gaussian
public import LeanGeometry.Huisken1990.ChartDivergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Ring

/-! # Pointwise Gaussian monotonicity identity in arbitrary codimension

The velocity is the mean curvature vector. The drift term uses the orthogonal
normal projection of the position relative to the spacetime center. The trace
is taken over a tangent frame, with no choice of a normal frame.
-/

namespace LeanGeometry.Ilmanen1995

open Set Huisken1990
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The ambient derivative of a field traced in a tangent orthonormal frame. -/
@[expose] public noncomputable def frameTangentialDivergence {n : ℕ}
    (v : Fin n → E) (Y : E → E) (x : E) : ℝ :=
  ∑ i, ⟪v i, fderiv ℝ Y x (v i)⟫_ℝ

/-- For a radial weight the trace of the weighted position field includes the
squared norm of the tangential position. -/
public theorem frameTangentialDivergence_weightedPosition {n : ℕ}
    (L : Submodule ℝ E) [L.HasOrthogonalProjection] (b : OrthonormalBasis (Fin n) ℝ L)
    {w : E → ℝ} {x : E} {k : ℝ} (hw : HasFDerivAt w (k • innerSL ℝ x) x) :
    frameTangentialDivergence (fun i ↦ (b i : E)) (fun y ↦ w y • y) x =
      n * w x + k * ‖L.starProjection x‖ ^ 2 := by
  have hY := hw.smul (hasFDerivAt_id x)
  have hterm (i : Fin n) :
      ⟪(b i : E), fderiv ℝ (fun y ↦ w y • y) x (b i : E)⟫_ℝ =
        w x + k * ⟪x, (b i : E)⟫_ℝ ^ 2 := by
    have hnorm : ‖(b i : E)‖ = 1 := b.norm_eq_one i
    rw [show fderiv ℝ (fun y ↦ w y • y) x = _ from hY.fderiv]
    simp [inner_add_right, real_inner_smul_right,
      hnorm, real_inner_comm (b i : E) x, pow_two, mul_assoc]
  have hsum : (∑ i, ⟪x, (b i : E)⟫_ℝ ^ 2) = ‖L.starProjection x‖ ^ 2 := by
    rw [← Submodule.coe_orthogonalProjectionOnto_apply]
    change (∑ i, ⟪x, (b i : E)⟫_ℝ ^ 2) = ‖L.orthogonalProjectionOnto x‖ ^ 2
    rw [← b.sum_sq_inner_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [L.inner_orthogonalProjectionOnto_eq_of_mem_right (b i) x]
  simp only [frameTangentialDivergence, hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]

/-- Tangential divergence of the backward-kernel position test field. The
position in this formula is already measured relative to the spatial center. -/
public theorem frameTangentialDivergence_backwardGaussian_position {n : ℕ}
    (L : Submodule ℝ E) [L.HasOrthogonalProjection] (b : OrthonormalBasis (Fin n) ℝ L)
    (t₀ t : ℝ) (x : E) :
    frameTangentialDivergence (fun i ↦ (b i : E))
        (fun z ↦ (backwardGaussian n t₀ z t / (2 * (t₀ - t))) • z) x =
      backwardGaussian n t₀ x t *
        ((n : ℝ) / (2 * (t₀ - t)) - ‖L.starProjection x‖ ^ 2 / (4 * (t₀ - t) ^ 2)) := by
  let d := 2 * (t₀ - t)
  let w := fun z : E ↦ backwardGaussian n t₀ z t
  have hw : HasFDerivAt (fun z ↦ w z / d) ((-w x / d ^ 2) • innerSL ℝ x) x := by
    have h := (hasFDerivAt_backwardGaussian_space n t₀ t x).const_mul (d⁻¹)
    simp only [d, w] at h ⊢
    convert h using 1
    · funext z
      rw [div_eq_inv_mul]
    · ext v
      simp only [_root_.smul_apply, smul_eq_mul, innerSL_apply_apply, div_eq_mul_inv]
      rw [← inv_pow]
      ring
  change frameTangentialDivergence (fun i ↦ (b i : E)) (fun z ↦ (w z / d) • z) x = _
  rw [frameTangentialDivergence_weightedPosition L b hw]
  change (n : ℝ) * (w x / d) + (-w x / d ^ 2) * ‖L.starProjection x‖ ^ 2 =
    w x * ((n : ℝ) / d - ‖L.starProjection x‖ ^ 2 / (4 * (t₀ - t) ^ 2))
  rw [show d ^ 2 = 4 * (t₀ - t) ^ 2 by dsimp [d]; ring]
  ring

/-- The tangential trace of an ambient derivative in an orthonormal basis of the
tangent space agrees with the inverse-Gram contraction in the chart frame.
This change of frame is valid in any ambient codimension. -/
public theorem frameTangentialDivergence_eq_dual_trace {n : ℕ} {v : Fin n → E}
    (hv : LinearIndependent ℝ v)
    (b : OrthonormalBasis (Fin n) ℝ (Submodule.span ℝ (range v))) (Y : E → E) (x : E) :
    frameTangentialDivergence (fun i ↦ (b i : E)) Y x =
      ∑ i, ⟪dualTangent v i, fderiv ℝ Y x (v i)⟫_ℝ := by
  let L := Submodule.span ℝ (range v)
  let w := dualTangent v
  let D := fderiv ℝ Y x
  have hdual (i j : Fin n) : ⟪w i, v j⟫_ℝ = if i = j then 1 else 0 := by
    have hdet := (Matrix.posDef_gram_of_linearIndependent hv).det_pos
    have hm := congrFun (congrFun ((Matrix.gram ℝ v).nonsing_inv_mul
      (isUnit_iff_ne_zero.mpr hdet.ne')) i) j
    simpa [w, dualTangent, sum_inner, real_inner_smul_left, Matrix.mul_apply, Matrix.one_apply] using hm
  have hexpand (z : E) (hz : z ∈ L) : ∑ i, ⟪w i, z⟫_ℝ • v i = z := by
    refine Submodule.span_induction (p := fun z _ ↦ ∑ i, ⟪w i, z⟫_ℝ • v i = z)
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i, rfl⟩
      simp only [hdual, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp
    · intro u z _ _ hu hz
      simp only [inner_add_right, add_smul, Finset.sum_add_distrib, hu, hz]
    · intro a u _ hu
      simp only [real_inner_smul_right, ← smul_smul, ← Finset.smul_sum, hu]
  have hterm (j : Fin n) :
      ⟪(b j : E), D (b j : E)⟫_ℝ =
        ∑ i, ⟪w i, (b j : E)⟫_ℝ * ⟪(b j : E), D (v i)⟫_ℝ := by
    calc
      _ = ⟪(b j : E), D (∑ i, ⟪w i, (b j : E)⟫_ℝ • v i)⟫_ℝ :=
        congrArg (fun z ↦ ⟪(b j : E), D z⟫_ℝ) (hexpand _ (b j).property).symm
      _ = _ := by simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
  have hpair (i : Fin n) :
      (∑ j, ⟪w i, (b j : E)⟫_ℝ * ⟪(b j : E), D (v i)⟫_ℝ) = ⟪w i, D (v i)⟫_ℝ := by
    have hmem : w i ∈ L := L.sum_mem (fun j _ ↦
      L.smul_mem _ (Submodule.subset_span (mem_range_self j)))
    have hrepr : (∑ j, ⟪(b j : E), w i⟫_ℝ • (b j : E)) = w i := by
      have h := congrArg (fun z : L ↦ (z : E)) (b.sum_repr' (⟨w i, hmem⟩ : L))
      simpa only [Submodule.coe_sum, Submodule.coe_smul, L.coe_inner] using h
    calc
      _ = ⟪(∑ j, ⟪(b j : E), w i⟫_ℝ • (b j : E)), D (v i)⟫_ℝ := by
        simp only [sum_inner, real_inner_smul_left]
        apply Finset.sum_congr rfl
        intro j _
        rw [real_inner_comm (b j : E) (w i)]
      _ = _ := by rw [hrepr]
  change (∑ j, ⟪(b j : E), D (b j : E)⟫_ℝ) = _
  simp only [hterm]
  rw [Finset.sum_comm]
  simp only [hpair, D, w]

/-- Express the ambient tangent trace as the material chart divergence of the
composed field. -/
public theorem frameTangentialDivergence_eq_material_dual_trace {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {F : X → E} {Y : E → E} {x : X}
    (e : Fin n → X) (hF : DifferentiableAt ℝ F x) (hY : DifferentiableAt ℝ Y (F x))
    (he : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i)))
    (b : OrthonormalBasis (Fin n) ℝ (Submodule.span ℝ (range (fun i ↦ fderiv ℝ F x (e i))))) :
    frameTangentialDivergence (fun i ↦ (b i : E)) Y (F x) =
      ∑ i, ⟪dualTangent (fun j ↦ fderiv ℝ F x (e j)) i, fderiv ℝ (Y ∘ F) x (e i)⟫_ℝ := by
  rw [frameTangentialDivergence_eq_dual_trace he]
  simp only [fderiv_comp x hY hF, ContinuousLinearMap.comp_apply]

variable [FiniteDimensional ℝ E]

/-- Pointwise Gaussian square completion for a material path and its area factor.
The flux term is the ambient tangential trace plus the pairing with the mean curvature
vector. The dissipation is the squared normal shrinker defect. The ambient codimension
and the center of the backward heat kernel are arbitrary. -/
public theorem hasDerivAt_backwardGaussian_mul_area_codim {n : ℕ}
    (L : Submodule ℝ E) (b : OrthonormalBasis (Fin n) ℝ L)
    (y : E) {t₀ t : ℝ} (ht : t < t₀) {F : ℝ → E} {H : E} (hF : HasDerivAt F H t)
    (hH : H ∈ Lᗮ) {J : ℝ → ℝ} (hJ : HasDerivAt J (-(‖H‖ ^ 2) * J t) t) :
    let x := F t - y
    let d := 2 * (t₀ - t)
    let ρ := backwardGaussian n t₀ x t
    let Y := fun z : E ↦ (backwardGaussian n t₀ z t / d) • z
    HasDerivAt (fun u ↦ backwardGaussian n t₀ (F u - y) u * J u)
      (J t * (frameTangentialDivergence (fun i ↦ (b i : E)) Y x +
        ⟪Y x, H⟫_ℝ - ρ * ‖H + d⁻¹ • Lᗮ.starProjection x‖ ^ 2)) t := by
  dsimp only
  let x := F t - y
  let τ := t₀ - t
  let d := 2 * τ
  let ρ := backwardGaussian n t₀ x t
  have hd : 0 < d := mul_pos (by norm_num) (sub_pos.mpr ht)
  have hnorm : ‖x‖ ^ 2 = ‖L.starProjection x‖ ^ 2 + ‖Lᗮ.starProjection x‖ ^ 2 :=
    Submodule.norm_sq_eq_add_norm_sq_starProjection x L
  have hinner : ⟪x, H⟫_ℝ = ⟪H, Lᗮ.starProjection x⟫_ℝ := by
    have hz : ⟪L.starProjection x, H⟫_ℝ = 0 :=
      L.inner_right_of_mem_orthogonal (L.starProjection_apply_mem x) hH
    calc
      _ = ⟪L.starProjection x + Lᗮ.starProjection x, H⟫_ℝ := by
        rw [L.starProjection_add_starProjection_orthogonal]
      _ = _ := by rw [inner_add_left, hz, zero_add, real_inner_comm]
  apply (hasDerivAt_backwardGaussian_mul_area n ht (hF.sub_const y) hJ).congr_deriv
  change ρ * J t * ((n : ℝ) / d - ⟪x, H⟫_ℝ / d - ‖x‖ ^ 2 / (4 * τ ^ 2) - ‖H‖ ^ 2) = _
  rw [frameTangentialDivergence_backwardGaussian_position L b]
  change _ = J t * (ρ * ((n : ℝ) / d - ‖L.starProjection x‖ ^ 2 / (4 * τ ^ 2)) +
    ⟪(ρ / d) • x, H⟫_ℝ - ρ * ‖H + d⁻¹ • Lᗮ.starProjection x‖ ^ 2)
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hd), mul_pow, real_inner_smul_left, hnorm, hinner,
    show 4 * τ ^ 2 = d ^ 2 by dsimp [d]; ring]
  simp only [div_eq_mul_inv, inv_pow]
  ring

end LeanGeometry.Ilmanen1995
