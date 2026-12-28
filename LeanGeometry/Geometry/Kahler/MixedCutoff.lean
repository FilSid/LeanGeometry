module

public import LeanGeometry.Geometry.Kahler.MixedRankOne
import LeanGeometry.Geometry.Complex.LeviTransform
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! # Exact cancellation for cutoffs pulled back from a short projection

Along the kernel of the holomorphic differential the Levi form of a
product picks up no derivatives of the cutoff. The cofactor formula
transfers this identity to the mixed density, without a rank assumption.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ}
section Chart
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "V" => (ι → ℂ)
local notation "W" => (κ → ℂ)

private theorem second_mul {f g : V → ℝ} {z : V}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (v w : V) :
    fderiv ℝ (fderiv ℝ (f * g)) z v w =
      f z * fderiv ℝ (fderiv ℝ g) z v w + fderiv ℝ f z v * fderiv ℝ g z w +
      (g z * fderiv ℝ (fderiv ℝ f) z v w + fderiv ℝ g z v * fderiv ℝ f z w) := by
  have he : fderiv ℝ (f * g) =ᶠ[𝓝 z] f • fderiv ℝ g + g • fderiv ℝ f := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hy hy'
    exact fderiv_mul (hy.differentiableAt two_ne_zero) (hy'.differentiableAt two_ne_zero)
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have hdg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have hd := ((hf.differentiableAt two_ne_zero).hasFDerivAt.smul hdg).add
    ((hg.differentiableAt two_ne_zero).hasFDerivAt.smul hdf)
  rw [(hd.congr_of_eventuallyEq he).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]

/-- Pulling back a cutoff through a holomorphic map contributes no Levi
or cross terms in a direction annihilated by its differential. -/
theorem leviValue_cutoff {F : V → W} {χ : W → ℝ} {g : V → ℝ} {z v : V}
    (hF : ContDiffAt ℂ 2 F z) (hχ : ContDiffAt ℝ 2 χ (F z)) (hg : ContDiffAt ℝ 2 g z)
    (hv : fderiv ℂ F z v = 0) :
    leviValue (fderiv ℝ (fderiv ℝ ((χ ∘ F) * g)) z) v v =
      (χ (F z) : ℂ) * leviValue (fderiv ℝ (fderiv ℝ g) z) v v := by
  let f := χ ∘ F
  have hf : ContDiffAt ℝ 2 f z := hχ.comp z (hF.restrict_scalars ℝ)
  have hd := (hχ.differentiableAt two_ne_zero).hasFDerivAt.comp z
    ((hF.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ)
  have hv₁ : fderiv ℝ f z v = 0 := by
    rw [hd.fderiv]
    change fderiv ℝ χ (F z) (fderiv ℂ F z v) = 0
    rw [hv, map_zero]
  have hv₂ : fderiv ℝ f z (Complex.I • v) = 0 := by
    rw [hd.fderiv]
    change fderiv ℝ χ (F z) (fderiv ℂ F z (Complex.I • v)) = 0
    rw [map_smul, hv, smul_zero, map_zero]
  have hzero : leviValue (fderiv ℝ (fderiv ℝ f) z) v v = 0 := by
    rw [leviValue_comp_complex hχ hF, hv]
    simp [leviValue]
    rfl
  have hadd : leviValue (fderiv ℝ (fderiv ℝ (f * g)) z) v v =
      (f z : ℂ) * leviValue (fderiv ℝ (fderiv ℝ g) z) v v +
      (g z : ℂ) * leviValue (fderiv ℝ (fderiv ℝ f) z) v v := by
    apply Complex.ext <;> simp only [leviValue, second_mul hf hg, hv₁, hv₂,
      Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;> ring
  rw [hadd, hzero, mul_zero, add_zero]
  rfl

end Chart

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X]
local notation "V" => (Fin (n + 1) → ℂ)
local notation "W" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- A cutoff depending only on the projection can be moved outside
the free Levi slot without derivative errors. -/
theorem mixedDensity_cutoff (w : ↥(closedForms (n + 1) X)) (u : X → W)
    (hu : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target → ContDiffAt ℂ 2 (u ∘ e.val.symm) z)
    (g : Fin n → FunR) (hg : ∀ i x, g i x = ‖u x i‖ ^ 2)
    (η q : FunR) (χ : W → ℝ) (hχ : ContDiff ℝ 2 χ)
    (hq : ∀ x, q x = χ (u x)) (x : X) :
    mixedDensity w (Fin.cons (ddC (n + 1) X (q * η)) (fun i ↦ ddC (n + 1) X (g i))) x =
      q x * mixedDensity w (Fin.cons (ddC (n + 1) X η) (fun i ↦ ddC (n + 1) X (g i))) x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  let F := u ∘ e.val.symm
  let J := LinearMap.toMatrix' (fderiv ℂ F (e.val x)).toLinearMap
  let v := cofactorVector J
  have hv : fderiv ℂ F (e.val x) v = 0 := by
    have hJ : ∀ y, J *ᵥ y = fderiv ℂ F (e.val x) y := LinearMap.toMatrix'_mulVec _
    rw [← hJ]
    exact funext (dotProduct_cofactorVector J)
  have hη : ContDiffAt ℝ 2 (η ∘ e.val.symm) (e.val x) :=
    (smooth_in_chart η e hz).of_le (by simp)
  have hprod : (⇑(q * η) ∘ e.val.symm) = (χ ∘ F) * (η ∘ e.val.symm) :=
    funext fun y ↦ congrArg (fun r ↦ r * η (e.val.symm y)) (hq (e.val.symm y))
  have he : χ (F (e.val x)) = q x := by simp only [F, Function.comp_apply, e.val.left_inv hx, hq]
  rw [mixedDensity_rank_one w _ u hu g hg, mixedDensity_rank_one w _ u hu g hg,
    metricMatrix_ddC _ e hz, metricMatrix_ddC _ e hz, dotProduct_leviMatrix,
    dotProduct_leviMatrix, hprod, leviValue_cutoff (hu e _ hz) hχ.contDiffAt hη hv, he,
    mul_div_assoc, Complex.re_ofReal_mul, mul_div_assoc]

end LeanGeometry.Kahler
