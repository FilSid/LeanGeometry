module

public import LeanGeometry.KahlerRicciFlow.CalabiKato
import all LeanGeometry.KahlerRicciFlow.KatoDirection
import all LeanGeometry.KahlerRicciFlow.CalabiDerivative
import all LeanGeometry.KahlerRicciFlow.CurvatureContinuity
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smooth dependence of the Calabi pairing on the metric

The two tensor arguments are separate real linear variables. This lets
us distinguish variation of the metric from variation of the tensor.
-/

public section
namespace KAWA
open Matrix Complex Set Filter
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 800000
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Tns" => (Fin n → Fin n → Fin n → ℂ)

/-- Real pairing on three-covariant tensors, evaluated without assuming
the two arguments equal. On the diagonal it is the Calabi contraction. -/
def calabiPair (G : Mat) : Tns →L[ℝ] Tns →L[ℝ] ℝ :=
  (show (Fin n → Mat) →L[ℝ] (Fin n → Mat) →L[ℝ] ℝ from LinearMap.toContinuousLinearMap {
    toFun := pairingInFirst G
    map_add' := by
      intro A B
      refine ContinuousLinearMap.ext fun C ↦ ?_
      change (pair G C (A + B)).re = (pair G C A).re + (pair G C B).re
      simp only [pair, Pi.add_apply, conjTranspose_add, Matrix.add_mul, trace_add,
        mul_add, Finset.sum_add_distrib, Complex.add_re]
    map_smul' := by
      intro r A
      refine ContinuousLinearMap.ext fun C ↦ ?_
      change (pair G C (r • A)).re = r • (pair G C A).re
      simp only [pair, Pi.smul_apply, conjTranspose_smul, star_trivial,
        Matrix.smul_mul, trace_smul, mul_smul_comm, ← Finset.smul_sum,
        Complex.smul_re] })

theorem calabiPair_apply (G : Mat) (A B : Fin n → Mat) : calabiPair G A B =
    (∑ k, ∑ l, G⁻¹ k l * (G⁻¹ * ((A l)ᴴ * G⁻¹ * B k)).trace).re := by
  rfl

theorem calabiPair_self (G : Mat) (A : Tns) :
    calabiPair G A A = (traceTensorSquare G G A).re := by rfl

private theorem smooth_mul {A B : Mat → Mat} {G : Mat}
    (hA : ContDiffAt ℝ ∞ A G) (hB : ContDiffAt ℝ ∞ B G) :
    ContDiffAt ℝ ∞ (fun m ↦ A m * B m) G := by
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ ↦ ((contDiffAt_pi.mp (contDiffAt_pi.mp hA i) k).mul
    (contDiffAt_pi.mp (contDiffAt_pi.mp hB k) j))

theorem contDiffAt_calabiPair {G : Mat} (hp : G.PosDef) :
    ContDiffAt ℝ ∞ (calabiPair (n := n)) G := by
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro A
  rw [contDiffWithinAt_clm_apply]
  intro B
  rw [contDiffWithinAt_univ]
  change ContDiffAt ℝ ∞ (fun m ↦ (pair m B A).re) G
  have hi := inverse_smooth (isUnit_iff_ne_zero.mpr hp.det_pos.ne')
  refine Complex.reCLM.contDiff.contDiffAt.comp G (f := fun m ↦ pair m B A) ?_
  refine ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun l _ ↦
    (contDiffAt_pi.mp (contDiffAt_pi.mp hi k) l).mul ?_
  let L := (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp G (smooth_mul hi
    (smooth_mul (smooth_mul (contDiffAt_const (c := (A l)ᴴ)) hi) (contDiffAt_const (c := B k))))

end
end KAWA
