module

public import LeanGeometry.Geometry.Kahler.RankOneSpan
public import LeanGeometry.Geometry.Kahler.MixedRankOne
public import LeanGeometry.Geometry.Kahler.ProjectionCutoff
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Ambient complex matrix tests on the regular locus

Pull each constant ambient matrix back by the holomorphic differential.
With a real closed form in the first slot, the Hermitian rank-one values
are precisely the real tests built from squared linear projections.
Complex linear combinations recover arbitrary ordered coordinate tests.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Set
open scoped Manifold ContDiff

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
local notation "V" => (Fin (n + 1) → ℂ)
local notation "W" => (Fin d → ℂ)
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "MatV" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

/-- Pullbacks of constant ambient (1,1) matrices in all but one slot,
divided by the fixed metric volume. -/
@[expose] noncomputable def ambientMixedDensity (w A : ↥(closedForms (n + 1) X))
    (p : X → W) : (Fin n → Mat) →ₘₗ[ℂ] (X → ℂ) :=
  MultilinearMap.pi fun x ↦
    let e := achart V x
    let z := e.val x
    let J := LinearMap.toMatrix' (fderiv ℂ (p ∘ e.val.symm) z).toLinearMap
    let pull : Mat →ₗ[ℂ] MatV :=
      { toFun := fun B ↦ Jᴴ * B * J
        map_add' := fun B C ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r B ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    let normalize : ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun c ↦ c / (metricMatrix w e z).det.re
        map_add' := fun _ _ ↦ add_div _ _ _
        map_smul' := fun r b ↦ by simp only [smul_eq_mul, RingHom.id_apply, mul_div_assoc] }
    normalize.compMultilinearMap
      ((mixedDet.curryLeft (metricMatrix A e z)).compLinearMap fun _ ↦ pull)

theorem ambientMixedDensity_apply (w A : ↥(closedForms (n + 1) X)) (p : X → W)
    (B : Fin n → Mat) (x : X) :
    let e := achart V x
    let z := e.val x
    let J := LinearMap.toMatrix' (fderiv ℂ (p ∘ e.val.symm) z).toLinearMap
    ambientMixedDensity w A p B x =
      mixedDet (Fin.cons (metricMatrix A e z) (fun i ↦ Jᴴ * B i * J)) /
        (metricMatrix w e z).det.re := rfl

/-- Holomorphicity of each linear projection of the ambient map. -/
theorem contDiffAt_linear_projection (p : X → W)
    (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target → ContDiffAt ℂ ω (p ∘ e.val.symm) z)
    (a : Fin n → W) (e : Chart (n + 1) X) (z : V) (hz : z ∈ e.val.target) :
    ContDiffAt ℂ ω ((fun x ↦ Matrix.of a *ᵥ p x) ∘ e.val.symm) z :=
  (Matrix.toLin' (Matrix.of a)).toContinuousLinearMap.contDiff.contDiffAt.comp z (hp e z hz)

variable [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X]

/-- For a tuple of Hermitian outer products the complex test is real
and agrees with the test built from squared linear projections. -/
theorem ambientMixedDensity_rank_one (w A : ↥(closedForms (n + 1) X)) (p : X → W)
    (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target → ContDiffAt ℂ ω (p ∘ e.val.symm) z)
    (a : Fin n → W) (x : X) :
    ambientMixedDensity w A p (fun i ↦ vecMulVec (star (a i)) (a i)) x =
      (mixedDensity w (Fin.cons A (fun i ↦ ddC _ X (smoothProjectionSq
        (fun y ↦ Matrix.of a *ᵥ p y) (contDiffAt_linear_projection p hp a) i))) x : ℂ) := by
  let e := achart V x
  let z := e.val x
  have hz : z ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
  let J := LinearMap.toMatrix' (fderiv ℂ (p ∘ e.val.symm) z).toLinearMap
  let u := fun y ↦ Matrix.of a *ᵥ p y
  let hu := contDiffAt_linear_projection p hp a
  let g := smoothProjectionSq u hu
  let B : Fin (n + 1) → ↥(closedForms (n + 1) X) := Fin.cons A (fun i ↦ ddC _ X (g i))
  have h₂ : ContDiffAt ℂ 2 (u ∘ e.val.symm) z := (hu e z hz).of_le (by simp)
  have hJ : LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap = Matrix.of a * J := by
    let L := Matrix.toLin' (Matrix.of a)
    have hd : HasFDerivAt (u ∘ e.val.symm)
        (L.toContinuousLinearMap.comp (fderiv ℂ (p ∘ e.val.symm) z)) z :=
      L.toContinuousLinearMap.hasFDerivAt.comp z ((hp e z hz).differentiableAt (by simp)).hasFDerivAt
    rw [hd.fderiv]
    change LinearMap.toMatrix' (L.comp (fderiv ℂ (p ∘ e.val.symm) z).toLinearMap) = _
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin']
  have he : (fun i ↦ metricMatrix (B i) e z) =
      Fin.cons (metricMatrix A e z) (fun i ↦ Jᴴ * vecMulVec (star (a i)) (a i) * J) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [B, Fin.cons_zero]
    · simp only [B, Fin.cons_succ]
      rw [metricMatrix_ddC_sq u j (g j) (smoothProjectionSq_apply u hu j) e hz h₂, hJ,
        mul_vecMulVec, vecMulVec_mul, ← star_vecMul]
      rfl
  have hr : (mixedDet (fun i ↦ metricMatrix (B i) e z)).im = 0 := by
    unfold B
    rw [mixedDet_ddC_sq A u g (smoothProjectionSq_apply u hu) e hz h₂]
    apply Complex.conj_eq_iff_im.mp
    rw [map_div₀, map_natCast]
    exact congrArg (fun c : ℂ ↦ c / (n + 1).factorial)
      (star_hermitian_pairing (metricMatrix_isHermitian A e hz) _ _)
  have hr' : ((mixedDet (fun i ↦ metricMatrix (B i) e z)).re : ℂ) =
      mixedDet (fun i ↦ metricMatrix (B i) e z) := Complex.ext rfl hr.symm
  rw [ambientMixedDensity_apply, mixedDensity_apply, Complex.ofReal_div, hr', he]

/-- Each complex ambient test density is a finite complex linear
combination of the real densities used in the projection test. -/
theorem ambientMixedDensity_mem_span (w A : ↥(closedForms (n + 1) X)) (p : X → W)
    (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target → ContDiffAt ℂ ω (p ∘ e.val.symm) z)
    (B : Fin n → Mat) :
    ambientMixedDensity w A p B ∈ Submodule.span ℂ (range (fun a : Fin n → W ↦ fun x ↦
      (mixedDensity w (Fin.cons A (fun i ↦ ddC _ X (smoothProjectionSq
        (fun y ↦ Matrix.of a *ᵥ p y) (contDiffAt_linear_projection p hp a) i))) x : ℂ))) := by
  refine Submodule.span_mono ?_ (multilinear_mem_span_rank_one (ambientMixedDensity w A p) B)
  rintro _ ⟨a, rfl⟩
  exact ⟨a, (funext (ambientMixedDensity_rank_one w A p hp a)).symm⟩

end LeanGeometry.Kahler
