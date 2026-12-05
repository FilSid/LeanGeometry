module

public import LeanGeometry.Huisken1990.InducedArea
public import LeanGeometry.Huisken1990.FirstVariation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! # Euclidean hypersurface first variation in spatial coordinates -/

namespace LeanGeometry.Huisken1990

open Matrix Set Filter
open scoped InnerProductSpace Topology

variable {ι X E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The tangent vectors dual to an independent family, obtained by raising
an index with the inverse Gram matrix. -/
@[expose] public noncomputable def dualTangent (v : ι → E) (i : ι) : E :=
  ∑ j, (Matrix.gram ℝ v)⁻¹ i j • v j

private theorem inner_dualTangent {v : ι → E} (hv : LinearIndependent ℝ v) (i j : ι) :
    ⟪dualTangent v i, v j⟫_ℝ = if i = j then 1 else 0 := by
  have hdet := (Matrix.posDef_gram_of_linearIndependent hv).det_pos
  have hm := congrFun (congrFun ((Matrix.gram ℝ v).nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet.ne')) i) j
  simpa [dualTangent, sum_inner, real_inner_smul_left, Matrix.mul_apply, Matrix.one_apply] using hm

private theorem hasDerivAt_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {x : X} (hf : DifferentiableAt ℝ f x) (d : X) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • d)) (fderiv ℝ f x d) 0 := by
  have hline := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id 0).smul_const d)
  have hc : HasDerivAt (fun s : ℝ ↦ x + s • d) d 0 := by
    convert hline using 1
    · rfl
    · simp
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • d) := by simpa using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt 0 hc

private theorem hasDerivAt_line_tangent {F : X → E} {x : X} (hF : ContDiffAt ℝ 2 F x) (d w : X) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (x + s • d) w) (fderiv ℝ (fderiv ℝ F) x d w) 0 := by
  have hDF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simpa using (hasDerivAt_line hDF d).clm_apply (hasDerivAt_const (0 : ℝ) w)

/-- The coordinate density of the induced surface measure. -/
@[expose] public noncomputable def surfaceDensity (F : X → E) (e : ι → X) (x : X) : ℝ :=
  Real.sqrt (Matrix.gram ℝ (fun i ↦ fderiv ℝ F x (e i))).det

/-- Differentiating the induced density in an arbitrary chart direction contracts
the second derivative of the parametrization with its dual tangent frame. -/
public theorem hasDerivAt_surfaceDensity {F : X → E} (e : ι → X) {x : X}
    (hF : ContDiffAt ℝ 2 F x) (himm : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i))) (d : X) :
    HasDerivAt (fun s : ℝ ↦ surfaceDensity F e (x + s • d))
      (surfaceDensity F e x * ∑ i, ⟪dualTangent (fun j ↦ fderiv ℝ F x (e j)) i,
        fderiv ℝ (fderiv ℝ F) x d (e i)⟫_ℝ) 0 := by
  let v (i : ι) := fderiv ℝ F x (e i)
  let w (i : ι) := fderiv ℝ (fderiv ℝ F) x d (e i)
  let G := Matrix.gram ℝ v
  let C : Matrix ι ι ℝ := Matrix.of fun i j ↦ ⟪v i, w j⟫_ℝ
  have hsym : Gᵀ = G := by ext i j; exact real_inner_comm _ _
  have htranspose : (G⁻¹ * Cᵀ).trace = (G⁻¹ * C).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hsym, Matrix.trace_mul_comm]
  have hm (i j : ι) : HasDerivAt
      (fun s : ℝ ↦ Matrix.gram ℝ (fun l ↦ fderiv ℝ F (x + s • d) (e l)) i j)
      ((C + Cᵀ) i j) 0 := by
    simpa [C, v, w, real_inner_comm (fderiv ℝ F x (e j)) (fderiv ℝ (fderiv ℝ F) x d (e i))] using
      (hasDerivAt_line_tangent hF d (e i)).inner ℝ (hasDerivAt_line_tangent hF d (e j))
  have hd : 0 < (Matrix.gram ℝ (fun i ↦ fderiv ℝ F (x + (0 : ℝ) • d) (e i))).det := by
    simpa using (Matrix.posDef_gram_of_linearIndependent himm).det_pos
  have htr : (G⁻¹ * C).trace = ∑ i, ⟪dualTangent v i, w i⟫_ℝ := by
    simp [G, C, Matrix.trace, Matrix.diag, Matrix.mul_apply, dualTangent, sum_inner, real_inner_smul_left]
  have hj := hasDerivAt_metricDensity hm hd
  simp only [zero_smul, add_zero] at hj
  convert hj using 1
  · rfl
  change Real.sqrt G.det * _ = Real.sqrt G.det * (G⁻¹ * (C + Cᵀ)).trace / 2
  rw [mul_add, Matrix.trace_add, htranspose, htr]
  ring

/-- The pointwise divergence identity in a hypersurface chart. The field `Y`
along the parametrization is written in its tangent and normal components:
`Y = ∑ βⁱ Fᵢ + ψ ν`. The flux components are `J βⁱ`. On the right the first
contraction is tangential divergence and the second is scalar mean curvature.
The proof differentiates the component expansion and the induced Gram density.
-/
public theorem chartDivergence_of_components {F N Y : X → E} (e : ι → X)
    {β : ι → X → ℝ} {ψ : X → ℝ} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (himm : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i)))
    (hN : DifferentiableAt ℝ N x)
    (hβ : ∀ i, DifferentiableAt ℝ (β i) x) (hψ : DifferentiableAt ℝ ψ x)
    (horth : ∀ i, ⟪fderiv ℝ F x (e i), N x⟫_ℝ = 0)
    (hsplit : Y =ᶠ[𝓝 x] (fun y ↦ ψ y • N y + ∑ i, β i y • fderiv ℝ F y (e i))) :
    (∑ i, deriv (fun s : ℝ ↦ surfaceDensity F e (x + s • e i) * β i (x + s • e i)) 0) =
      surfaceDensity F e x * ((∑ i, ⟪dualTangent (fun j ↦ fderiv ℝ F x (e j)) i,
        fderiv ℝ Y x (e i)⟫_ℝ) - ψ x *
        ∑ i, ⟪dualTangent (fun j ↦ fderiv ℝ F x (e j)) i, fderiv ℝ N x (e i)⟫_ℝ) := by
  let v (i : ι) := fderiv ℝ F x (e i)
  let w := dualTangent v
  let D (i : ι) := fderiv ℝ (β i) x (e i)
  let A (i : ι) := ⟪w i, fderiv ℝ N x (e i)⟫_ℝ
  let S (i j : ι) := ⟪w i, fderiv ℝ (fderiv ℝ F) x (e j) (e i)⟫_ℝ
  let J := surfaceDensity F e x
  have hHess := hF.isSymmSndFDerivAt (by simp)
  have hDF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have htan (j : ι) : HasFDerivAt (fun y ↦ fderiv ℝ F y (e j))
      ((fderiv ℝ (fderiv ℝ F) x).flip (e j)) x := by
    simpa using hDF.hasFDerivAt.clm_apply (hasFDerivAt_const (e j) x)
  have hs := (hψ.hasFDerivAt.smul hN.hasFDerivAt).add
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ (hβ j).hasFDerivAt.smul (htan j)))
  have hder := (hsplit.fderiv_eq (𝕜 := ℝ)).trans hs.fderiv
  have hdot (i : ι) : ⟪w i, N x⟫_ℝ = 0 := by
    simp [w, dualTangent, v, sum_inner, real_inner_smul_left, horth]
  have hcomponent (i : ι) : ⟪w i, fderiv ℝ Y x (e i)⟫_ℝ =
      ψ x * A i + D i + ∑ j, β j x * S i j := by
    rw [hder]
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, _root_.sum_apply, inner_add_right,
      inner_sum, real_inner_smul_right, hdot, mul_zero, add_zero, ContinuousLinearMap.flip_apply]
    simp only [Finset.sum_add_distrib, show ∀ j, ⟪w i, fderiv ℝ F x (e j)⟫_ℝ =
      if i = j then 1 else 0 from fun j ↦ inner_dualTangent himm i j]
    simp [A, S, D, hHess.eq (e i), mul_ite, add_assoc, add_comm]
  have hflux (i : ι) :
      deriv (fun s : ℝ ↦ surfaceDensity F e (x + s • e i) * β i (x + s • e i)) 0 =
        J * ((∑ j, S j i) * β i x + D i) := by
    rw [((hasDerivAt_surfaceDensity e hF himm (e i)).fun_mul (hasDerivAt_line (hβ i) (e i))).deriv]
    simp only [zero_smul, add_zero, D, J, S, w, v]
    ring
  change _ = J * ((∑ i, ⟪w i, fderiv ℝ Y x (e i)⟫_ℝ) - ψ x * ∑ i, A i)
  simp only [hflux, hcomponent, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  have hswap : (∑ i, (∑ j, S j i) * β i x) = ∑ i, ∑ j, β j x * S i j := by
    rw [Finset.sum_comm (f := fun i j ↦ β j x * S i j)]
    simp_rw [Finset.sum_mul, mul_comm]
  rw [hswap]
  ring

private theorem contDiffAt_matrixDet {G : X → Matrix ι ι ℝ} {x : X}
    (hg : ∀ i j, ContDiffAt ℝ 1 (fun y ↦ G y i j) x) :
    ContDiffAt ℝ 1 (fun y ↦ (G y).det) x := by
  let D : (ι → ℝ) [⋀^ι]→L[ℝ] ℝ :=
    { Matrix.detRowAlternating with cont := continuous_id.matrix_det }
  have hm : ContDiffAt ℝ 1 (fun y i j ↦ G y i j) x :=
    contDiffAt_pi.2 fun i ↦ contDiffAt_pi.2 (hg i)
  exact D.1.contDiff.contDiffAt.comp x hm

/-- The inverse-Gram dual of a varying independent C¹ frame is C¹. -/
public theorem contDiffAt_dualTangent {v : ι → X → E} {x : X}
    (hv : ∀ i, ContDiffAt ℝ 1 (v i) x) (hind : LinearIndependent ℝ (fun i ↦ v i x)) (i : ι) :
    ContDiffAt ℝ 1 (fun y ↦ dualTangent (fun j ↦ v j y) i) x := by
  let G (y : X) := Matrix.gram ℝ (fun j ↦ v j y)
  have hg (a b : ι) : ContDiffAt ℝ 1 (fun y ↦ G y a b) x := (hv a).inner ℝ (hv b)
  have hd : (G x).det ≠ 0 := (Matrix.posDef_gram_of_linearIndependent hind).det_pos.ne'
  have hinv (j : ι) : ContDiffAt ℝ 1 (fun y ↦ (G y)⁻¹ i j) x := by
    simp_rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul, Matrix.adjugate_apply]
    apply ((contDiffAt_matrixDet hg).inv hd).mul
    apply contDiffAt_matrixDet
    intro a b
    by_cases heq : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiffAt_const
    · simpa only [Matrix.updateRow_ne heq] using hg a b
  exact ContDiffAt.sum fun j _ ↦ (hinv j).smul (hv j)

/-- In a hypersurface frame the inverse-Gram dual recovers every ambient vector
from its tangent and unit-normal components. -/
public theorem tangentNormal_expansion {v : ι → E} {ν : E}
    (hv : LinearIndependent ℝ v) (horth : ∀ i, ⟪v i,ν⟫_ℝ = 0) (hn : ‖ν‖ = 1)
    (hspan : Submodule.span ℝ (insert ν (range v)) = ⊤) (Y : E) :
    Y = ⟪ν,Y⟫_ℝ • ν + ∑ i, ⟪dualTangent v i,Y⟫_ℝ • v i := by
  let L : E →ₗ[ℝ] E := ((innerSL ℝ ν).smulRight ν).toLinearMap +
    ∑ i, ((innerSL ℝ (dualTangent v i)).smulRight (v i)).toLinearMap
  have hL (y : E) : L y = ⟪ν,y⟫_ℝ • ν + ∑ i, ⟪dualTangent v i,y⟫_ℝ • v i := by
    simp [L]
  have heq : LinearMap.id (R := ℝ) (M := E) = L := by
    apply LinearMap.ext_on hspan
    rintro y (rfl | ⟨i, rfl⟩)
    · rw [hL]
      simp [dualTangent, sum_inner, real_inner_smul_left, horth, hn]
    · have hni := (real_inner_comm _ _).trans (horth i)
      rw [hL]
      simp [hni, inner_dualTangent hv, ite_smul]
  exact (LinearMap.congr_fun heq Y).trans (hL Y)

/-- Pointwise first variation for any smooth ambient field on a hypersurface
chart. The frame assumptions assert that the tangent vectors are independent
and, together with the orthogonal unit normal, span the ambient space locally.
The flux uses the actual coefficients of the field in the dual tangent frame.
The normal-derivative trace uses the sign convention `Hvec = -H ν`. -/
public theorem chartDivergence {F N : X → E} {Y : E → E} (e : ι → X) {x : X}
    (hF : ContDiffAt ℝ 2 F x) (hN : DifferentiableAt ℝ N x)
    (hY : DifferentiableAt ℝ Y (F x))
    (hframe : ∀ᶠ y in 𝓝 x, LinearIndependent ℝ (fun i ↦ fderiv ℝ F y (e i)) ∧
      ‖N y‖ = 1 ∧ (∀ i, ⟪fderiv ℝ F y (e i), N y⟫_ℝ = 0) ∧
      Submodule.span ℝ (insert (N y) (range (fun i ↦ fderiv ℝ F y (e i)))) = ⊤) :
    (∑ i, deriv (fun s : ℝ ↦ surfaceDensity F e (x + s • e i) *
      ⟪dualTangent (fun j ↦ fderiv ℝ F (x + s • e i) (e j)) i, Y (F (x + s • e i))⟫_ℝ) 0) =
      surfaceDensity F e x * ((∑ i, ⟪dualTangent (fun j ↦ fderiv ℝ F x (e j)) i,
        fderiv ℝ Y (F x) (fderiv ℝ F x (e i))⟫_ℝ) - ⟪N x, Y (F x)⟫_ℝ *
        ∑ i, ⟪dualTangent (fun j ↦ fderiv ℝ F x (e j)) i, fderiv ℝ N x (e i)⟫_ℝ) := by
  let v (i : ι) (y : X) := fderiv ℝ F y (e i)
  let β (i : ι) (y : X) := ⟪dualTangent (fun j ↦ v j y) i, Y (F y)⟫_ℝ
  let ψ (y : X) := ⟪N y, Y (F y)⟫_ℝ
  obtain ⟨hind, _, hn, _⟩ := hframe.self_of_nhds
  have hv (i : ι) : ContDiffAt ℝ 1 (v i) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hZ := hY.comp x (hF.differentiableAt (by norm_num))
  have hβ (i : ι) : DifferentiableAt ℝ (β i) x :=
    ((contDiffAt_dualTangent hv hind i).differentiableAt one_ne_zero).inner ℝ hZ
  have hψ : DifferentiableAt ℝ ψ x := hN.inner ℝ hZ
  have hsplit : Y ∘ F =ᶠ[𝓝 x] (fun y ↦ ψ y • N y + ∑ i, β i y • fderiv ℝ F y (e i)) := by
    filter_upwards [hframe] with y hy
    exact tangentNormal_expansion hy.1 hy.2.2.1 hy.2.1 hy.2.2.2 (Y (F y))
  have h := chartDivergence_of_components e hF hind hN hβ hψ hn hsplit
  simpa only [fderiv_comp x hY (hF.differentiableAt (by norm_num)), ContinuousLinearMap.comp_apply]
    using h

/-- The actual flux in the coordinate divergence identity is C¹ wherever the
parametrization is C² with independent tangent vectors and the ambient field is C¹. -/
public theorem contDiffAt_chartFlux {F : X → E} {Y : E → E} (e : ι → X) {x : X}
    (hF : ContDiffAt ℝ 2 F x) (hY : ContDiffAt ℝ 1 Y (F x))
    (himm : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i))) (i : ι) :
    ContDiffAt ℝ 1 (fun y ↦ surfaceDensity F e y *
      ⟪dualTangent (fun j ↦ fderiv ℝ F y (e j)) i, Y (F y)⟫_ℝ) x := by
  let v (j : ι) (y : X) := fderiv ℝ F y (e j)
  have hv (j : ι) : ContDiffAt ℝ 1 (v j) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hg (a b : ι) : ContDiffAt ℝ 1 (fun y ↦ Matrix.gram ℝ (fun j ↦ v j y) a b) x :=
    (hv a).inner ℝ (hv b)
  have hJ := (contDiffAt_matrixDet hg).sqrt (Matrix.posDef_gram_of_linearIndependent himm).det_pos.ne'
  exact hJ.mul ((contDiffAt_dualTangent hv himm i).inner ℝ (hY.comp x (hF.of_le (by norm_num))))

/-- Orthogonal-frame divergence agrees with its contraction in any tangent
frame. Both sides evaluate the same ambient derivative on the hypersurface. -/
public theorem tangentialDivergence_eq_dual_trace {n : ℕ}
    (b : OrthonormalBasis (Fin (n+1)) ℝ E) (v : ι → E) (hv : LinearIndependent ℝ v)
    (horth : ∀ i, ⟪v i,b 0⟫_ℝ = 0)
    (hspan : Submodule.span ℝ (insert (b 0) (range v)) = ⊤) (Y : E → E) (x : E) :
    tangentialDivergence b Y x = ∑ i, ⟪dualTangent v i, fderiv ℝ Y x (v i)⟫_ℝ := by
  let L := fderiv ℝ Y x
  have hnormal (i : ι) : ⟪dualTangent v i, b 0⟫_ℝ = 0 := by
    simp [dualTangent, sum_inner, real_inner_smul_left, horth]
  have hterm (j : Fin n) : ⟪b j.succ, L (b j.succ)⟫_ℝ =
      ∑ i, ⟪dualTangent v i, b j.succ⟫_ℝ * ⟪b j.succ, L (v i)⟫_ℝ := by
    have h := tangentNormal_expansion hv horth (b.orthonormal.norm_eq_one 0) hspan (b j.succ)
    have hperp : ⟪b 0, b j.succ⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (Fin.succ_ne_zero j).symm
    rw [hperp, zero_smul, zero_add] at h
    conv_lhs => arg 3; rw [h]
    simp [map_sum, inner_sum, real_inner_smul_right]
  have hresolve (i : ι) : ∑ j : Fin n,
      ⟪dualTangent v i, b j.succ⟫_ℝ * ⟪b j.succ, L (v i)⟫_ℝ =
      ⟪dualTangent v i, L (v i)⟫_ℝ := by
    have h := b.sum_inner_mul_inner (dualTangent v i) (L (v i))
    rwa [Fin.sum_univ_succ, hnormal, zero_mul, zero_add] at h
  change (∑ j : Fin n, ⟪b j.succ, L (b j.succ)⟫_ℝ) = _
  simp only [hterm]
  rw [Finset.sum_comm]
  simp only [hresolve, L]

/-- The coordinate Laplace–Beltrami operator applied to the immersion is its
mean curvature vector, `Δ_g F = -H ν`. The left side is the divergence-form
expression with the inverse Gram coefficients and density of the induced metric. -/
public theorem chartLaplacian_position {F N : X → E} (e : ι → X) {x : X}
    (hF : ContDiffAt ℝ 2 F x) (hN : DifferentiableAt ℝ N x)
    (hframe : ∀ᶠ y in 𝓝 x, LinearIndependent ℝ (fun i ↦ fderiv ℝ F y (e i)) ∧
      ‖N y‖ = 1 ∧ (∀ i, ⟪fderiv ℝ F y (e i), N y⟫_ℝ = 0) ∧
      Submodule.span ℝ (insert (N y) (range (fun i ↦ fderiv ℝ F y (e i)))) = ⊤) :
    (surfaceDensity F e x)⁻¹ • (∑ i, deriv (fun s : ℝ ↦ surfaceDensity F e (x + s • e i) •
      dualTangent (fun j ↦ fderiv ℝ F (x + s • e i) (e j)) i) 0) =
      -(∑ i, ⟪dualTangent (fun j ↦ fderiv ℝ F x (e j)) i, fderiv ℝ N x (e i)⟫_ℝ) • N x := by
  let v (j : ι) (y : X) := fderiv ℝ F y (e j)
  let w (i : ι) (y : X) := dualTangent (fun j ↦ v j y) i
  let J := surfaceDensity F e
  have hv (i : ι) : ContDiffAt ℝ 1 (v i) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hg (a b : ι) : ContDiffAt ℝ 1 (fun y ↦ Matrix.gram ℝ (fun j ↦ v j y) a b) x :=
    (hv a).inner ℝ (hv b)
  have hind := hframe.self_of_nhds.1
  have hdet := (Matrix.posDef_gram_of_linearIndependent hind).det_pos
  have hJ : DifferentiableAt ℝ J x := ((contDiffAt_matrixDet hg).sqrt hdet.ne').differentiableAt one_ne_zero
  have hJ₀ : J x ≠ 0 := (Real.sqrt_pos.2 hdet).ne'
  apply ext_inner_right ℝ
  intro a
  have hinner (i : ι) :
      ⟪deriv (fun s : ℝ ↦ J (x + s • e i) • w i (x + s • e i)) 0, a⟫_ℝ =
      deriv (fun s : ℝ ↦ J (x + s • e i) * ⟪w i (x + s • e i), a⟫_ℝ) 0 := by
    have hfield : DifferentiableAt ℝ (fun y ↦ J y • w i y) x :=
      hJ.smul ((contDiffAt_dualTangent hv hind i).differentiableAt one_ne_zero)
    have hcurve := hasDerivAt_line hfield (e i)
    have hd := (hcurve.inner ℝ (hasDerivAt_const (0 : ℝ) a)).deriv
    rw [hcurve.deriv]
    symm
    simpa only [real_inner_smul_left, inner_zero_right, zero_add] using hd
  have hd := chartDivergence (Y := fun _ ↦ a) e hF hN (differentiableAt_const _) hframe
  simp only [fderiv_const_apply, _root_.zero_apply, inner_zero_right,
    Finset.sum_const_zero, zero_sub] at hd
  rw [real_inner_smul_left, sum_inner, real_inner_smul_left]
  change (J x)⁻¹ * ∑ i, ⟪deriv (fun s : ℝ ↦ J (x + s • e i) • w i (x + s • e i)) 0, a⟫_ℝ = _
  simp only [hinner]
  rw [show (∑ i, deriv (fun s : ℝ ↦ J (x + s • e i) * ⟪w i (x + s • e i), a⟫_ℝ) 0) =
    J x * -(⟪N x, a⟫_ℝ * ∑ i, ⟪w i x, fderiv ℝ N x (e i)⟫_ℝ) from hd,
    inv_mul_cancel_left₀ hJ₀]
  ring

/-- Change of parametrization for the surface density in a fixed basis. The
absolute Jacobian accommodates orientation reversal and the identity also holds
at rank loss. -/
public theorem surfaceDensity_comp_basis (b : Module.Basis ι ℝ X)
    {φ : X → X} {F : X → E} {x : X}
    (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F (φ x)) :
    surfaceDensity (F ∘ φ) b x =
      |(fderiv ℝ φ x).toLinearMap.det| * surfaceDensity F b (φ x) := by
  let A := LinearMap.toMatrix b b (fderiv ℝ φ x).toLinearMap
  let v (j : ι) := fderiv ℝ F (φ x) (b j)
  have ht (i : ι) : fderiv ℝ (F ∘ φ) x (b i) = ∑ j, A j i • v j := by
    rw [fderiv_comp x hF hφ, ContinuousLinearMap.comp_apply]
    conv_lhs => arg 2; rw [← b.sum_repr ((fderiv ℝ φ x) (b i))]
    simp only [A, v, LinearMap.toMatrix_apply, map_sum, map_smul,
      ContinuousLinearMap.coe_coe]
  have hg : Matrix.gram ℝ (fun i ↦ fderiv ℝ (F ∘ φ) x (b i)) =
      Aᵀ * (Matrix.gram ℝ v * A) := by
    ext i j
    simp only [Matrix.gram_apply, ht, sum_inner, real_inner_smul_left, inner_sum,
      real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_comm, mul_left_comm]
  change Real.sqrt (Matrix.gram ℝ (fun i ↦ fderiv ℝ (F ∘ φ) x (b i))).det =
    |(fderiv ℝ φ x).toLinearMap.det| * Real.sqrt (Matrix.gram ℝ v).det
  rw [hg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rw [show A.det * ((Matrix.gram ℝ v).det * A.det) = A.det ^ 2 * (Matrix.gram ℝ v).det by ring]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, show A.det = _ from LinearMap.det_toMatrix b _]

/-- Change of parametrization for the surface density in the standard basis
of the coordinate function space. -/
public theorem surfaceDensity_comp {φ : (ι → ℝ) → (ι → ℝ)} {F : (ι → ℝ) → E} {x : ι → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F (φ x)) :
    surfaceDensity (F ∘ φ) (fun i ↦ Pi.single i 1) x =
      |(fderiv ℝ φ x).toLinearMap.det| * surfaceDensity F (fun i ↦ Pi.single i 1) (φ x) := by
  have hBasis : (⇑(Pi.basisFun ℝ ι)) = (fun i ↦ Pi.single i (1 : ℝ)) :=
    funext (Pi.basisFun_apply ℝ ι)
  simpa only [hBasis] using surfaceDensity_comp_basis (Pi.basisFun ℝ ι) hφ hF

end LeanGeometry.Huisken1990
