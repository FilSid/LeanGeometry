module

public import LeanGeometry.Geometry.Kahler.FiberVarianceField
public import LeanGeometry.Geometry.Kahler.FiberVarianceSymmetry

/-! # The vector field used for the second integration by parts

Differentiating the field in its own antiholomorphic direction
transforms tensorially. The derivative of the holomorphic frame
change disappears upon taking the antiholomorphic derivative.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter
open scoped ContDiff Manifold Matrix.Norms.Elementwise Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- Antiholomorphic differential applied to the field itself. -/
@[expose] noncomputable def barAcceleration (Z : V → V) (z : V) : V :=
  wirtingerBar Z z (Z z)

private theorem bar_pushforward {P Z W : V → V} {z : V}
    (hp : ContDiffAt ℂ ω P z) (hZ : DifferentiableAt ℝ Z z) (hW : DifferentiableAt ℝ W (P z))
    (h : (fun y ↦ fderiv ℂ P y (Z y)) =ᶠ[𝓝 z] W ∘ P) (v : V) :
    fderiv ℂ P z (wirtingerBar Z z v) = wirtingerBar W (P z) (fderiv ℂ P z v) := by
  let J (y : V) : M := LinearMap.toMatrix' (fderiv ℂ P y).toLinearMap
  have hJ : DifferentiableAt ℂ J z := by
    have hd := hp.fderiv_right (m := ω) (by simp)
    change DifferentiableAt ℂ (fun y ↦ (J y : Fin n → Fin n → ℂ)) z
    refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
    exact (contDiffAt_pi.mp (hd.clm_apply (contDiffAt_const (c := Pi.single j 1))) i).differentiableAt
      (by simp)
  have hj : wirtingerBar J z v = 0 := by
    erw [wirtingerBar, hJ.fderiv_restrictScalars ℝ]
    change (2 : ℂ)⁻¹ • (fderiv ℂ J z v + I • fderiv ℂ J z (I • v)) = _
    rw [map_smul, smul_smul, I_mul_I, neg_smul, one_smul, add_neg_cancel, smul_zero]
  have he : (fun y ↦ J y *ᵥ Z y) =ᶠ[𝓝 z] W ∘ P :=
    (EventuallyEq.of_eq (funext fun y ↦ LinearMap.toMatrix'_mulVec
      (fderiv ℂ P y).toLinearMap (Z y))).trans h
  have hp' := hp.differentiableAt (by simp)
  calc
    _ = J z *ᵥ wirtingerBar Z z v := (LinearMap.toMatrix'_mulVec _ _).symm
    _ = wirtingerBar (fun y ↦ J y *ᵥ Z y) z v := by
      rw [wirtingerBar_mulVec (hJ.restrictScalars ℝ) hZ, hj, zero_mulVec, zero_add]
    _ = wirtingerBar (W ∘ P) z v := by rw [wirtingerBar, wirtingerBar, he.fderiv_eq]
    _ = _ := by
      rw [wirtingerBar, wirtingerBar, fderiv_comp z hW (hp'.restrictScalars ℝ),
        hp'.fderiv_restrictScalars ℝ]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', map_smul]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {Z : Chart n X → (Fin n → ℂ) → Fin n → ℂ}

theorem IsSmoothChartField.barAcceleration_field (hZ : IsSmoothChartField Z) :
    IsSmoothChartField (fun e ↦ barAcceleration (Z e)) where
  smooth e z hz := by
    have hs := hZ.smooth e z hz
    have hd := hs.fderiv_right (m := ∞) (by simp)
    exact ((hd.clm_apply hs).add ((hd.clm_apply (hs.const_smul I)).const_smul I)).const_smul
      (2 : ℂ)⁻¹
  change e q z hz hx := by
    let P := q.val ∘ e.val.symm
    have he : (fun y ↦ fderiv ℂ P y (Z e y)) =ᶠ[𝓝 z] Z q ∘ P := by
      filter_upwards [e.val.open_target.eventually_mem hz, (e.val.continuousAt_symm hz).eventually
        (q.val.open_source.eventually_mem hx)] with y hy hy'
      exact hZ.change e q y hy hy'
    have hq : P z ∈ q.val.target := q.val.map_source hx
    have hp : ContDiffAt ℂ ω P z := chart_change_contDiffAt e q hz hx
    change fderiv ℂ P z (wirtingerBar (Z e) z (Z e z)) =
      wirtingerBar (Z q) (P z) (Z q (P z))
    rw [bar_pushforward hp ((hZ.smooth e z hz).differentiableAt (by simp))
      ((hZ.smooth q _ hq).differentiableAt (by simp)) he]
    exact congrArg _ he.self_of_nhds

end LeanGeometry.Kahler
