module

public import LeanGeometry.Geometry.Kahler.MixedDensity
public import LeanGeometry.Geometry.Kahler.MixedCofactor
import LeanGeometry.Geometry.Complex.LeviTransform
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! # Mixed densities from a holomorphic projection

The Levi matrix of a squared coordinate is the outer product of one row
of the complex Jacobian. With one fewer coordinates than the dimension
the mixed density evaluates its free slot on the signed maximal minors.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix
open scoped ContDiff Manifold ComplexOrder

variable {m n : ℕ} {X : Type*} [TopologicalSpace X]
local notation "W" => (Fin m → ℂ)

/-- The Levi form of one squared coordinate is its rank-one Hermitian pairing. -/
theorem leviValue_norm_sq (i : Fin m) (z v w : W) :
    leviValue (fderiv ℝ (fderiv ℝ (fun y : W ↦ ‖y i‖ ^ 2)) z) v w = star (v i) * w i := by
  let R := Complex.reCLM.comp (ContinuousLinearMap.proj i : W →L[ℝ] ℂ)
  let S := Complex.imCLM.comp (ContinuousLinearMap.proj i : W →L[ℝ] ℂ)
  let H : W →L[ℝ] W →L[ℝ] ℝ := R.smulRight R + R.smulRight R + (S.smulRight S + S.smulRight S)
  have hF : fderiv ℝ (fun y : W ↦ ‖y i‖ ^ 2) = (H : W → W →L[ℝ] ℝ) := by
    have he : (fun y : W ↦ ‖y i‖ ^ 2) =
        (R : W → ℝ) * R + (S : W → ℝ) * S := by
      funext y
      rw [Complex.sq_norm, Complex.normSq_apply]
      rfl
    rw [he]
    funext y
    exact ((R.hasFDerivAt.mul R.hasFDerivAt).add (S.hasFDerivAt.mul S.hasFDerivAt)).fderiv
  rw [hF, H.hasFDerivAt.fderiv]
  apply Complex.ext <;> simp only [leviValue, H, R, S, _root_.add_apply,
    ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Pi.smul_apply, Complex.I_re, Complex.I_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im] <;> ring

section General

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- The chart matrix of the Levi form of one squared holomorphic coordinate. -/
theorem metricMatrix_ddC_sq (u : X → W) (i : Fin m) (g : FunR) (hg : ∀ x, g x = ‖u x i‖ ^ 2)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hu : ContDiffAt ℂ 2 (u ∘ e.val.symm) z) :
    let J := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
    metricMatrix (ddC n X g) e z = vecMulVec (star (J i)) (J i) := by
  let J := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
  have hJ : ∀ v, J *ᵥ v = fderiv ℂ (u ∘ e.val.symm) z v := LinearMap.toMatrix'_mulVec _
  have hf : ContDiffAt ℝ 2 (fun y : W ↦ ‖y i‖ ^ 2) ((u ∘ e.val.symm) z) :=
    (contDiffAt_pi.mp (contDiffAt_id (𝕜 := ℝ) (x := (u ∘ e.val.symm) z)) i).norm_sq ℂ
  rw [metricMatrix_ddC g e hz, show g ∘ e.val.symm =
    (fun y : W ↦ ‖y i‖ ^ 2) ∘ (u ∘ e.val.symm) from funext fun y ↦ hg _]
  refine Matrix.ext fun j k ↦ ?_
  rw [leviMatrix, Matrix.of_apply, leviValue_comp_complex hf hu, leviValue_norm_sq, ← hJ, ← hJ,
    Matrix.mulVec_single_one, Matrix.mulVec_single_one, vecMulVec_apply, Pi.star_apply]
  rfl

theorem posSemidef_metricMatrix_ddC_sq (u : X → W) (i : Fin m) (g : FunR)
    (hg : ∀ x, g x = ‖u x i‖ ^ 2) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hu : ContDiffAt ℂ 2 (u ∘ e.val.symm) z) :
    (metricMatrix (ddC n X g) e z).PosSemidef := by
  rw [metricMatrix_ddC_sq u i g hg e hz hu]
  exact Matrix.posSemidef_vecMulVec_star_self _

end General

variable [ChartedSpace (Fin (n + 1) → ℂ) X] [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X]
local notation "V" => (Fin (n + 1) → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- The numerator in an arbitrary chart, before dividing by the
reference volume. -/
theorem mixedDet_ddC_sq (A : ↥(closedForms (n + 1) X)) (u : X → Fin n → ℂ)
    (g : Fin n → FunR) (hg : ∀ i x, g i x = ‖u x i‖ ^ 2)
    (e : Chart (n + 1) X) {z : V} (hz : z ∈ e.val.target)
    (hu : ContDiffAt ℂ 2 (u ∘ e.val.symm) z) :
    let J := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
    let v := cofactorVector J
    mixedDet (fun i ↦ metricMatrix
      ((Fin.cons A (fun j ↦ ddC (n + 1) X (g j)) : Fin (n + 1) → ↥(closedForms (n + 1) X)) i) e z) =
      (star v ⬝ᵥ (metricMatrix A e z *ᵥ v)) / (n + 1).factorial := by
  let J := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
  refine Eq.trans ?_ (mixedDet_cofactorVector (metricMatrix A e z) J)
  congr 1
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Fin.cons_zero]
  · simp only [Fin.cons_succ]
    exact metricMatrix_ddC_sq u j (g j) (hg j) e hz hu

/-- A short holomorphic projection reduces the mixed density to a
single evaluation of the remaining form. -/
theorem mixedDensity_rank_one (w A : ↥(closedForms (n + 1) X)) (u : X → Fin n → ℂ)
    (hu : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target → ContDiffAt ℂ 2 (u ∘ e.val.symm) z)
    (g : Fin n → FunR) (hg : ∀ i x, g i x = ‖u x i‖ ^ 2) (x : X) :
    let e := achart V x
    let z := e.val x
    let v := cofactorVector (LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap)
    mixedDensity w (Fin.cons A (fun i ↦ ddC (n + 1) X (g i))) x =
      ((star v ⬝ᵥ (metricMatrix A e z *ᵥ v)) / (n + 1).factorial).re /
        (metricMatrix w e z).det.re := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  rw [mixedDensity_apply, mixedDet_ddC_sq A u g hg e hz (hu e _ hz)]

end LeanGeometry.Kahler
