module

public import LeanGeometry.GMT.QValued.DLSCompression
public import LeanGeometry.GMT.QValued.DLSVariationCompact
import LeanGeometry.GMT.QValued.DLSVariationRadialTest
import LeanGeometry.GMT.QValued.DLSBoundedExtension

/-!
# Exact energy identity for radial compression

On a homogeneous map the derivative annihilates the radial vector.
The mixed term therefore vanishes upon summation over the coordinate basis.
-/

public section

noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff Topology

variable {m n Q : ℕ}
local notation "X" => Source m
open TopologicalSpace
open scoped RealInnerProductSpace NNReal
attribute [local instance] matchingMetric
local notation "Y" => Source n
local notation "Z" => Sym (Source n) Q
local notation "𝔹" => ball (0:X) 1
local notation "𝒰" => Opens.mk (ball (0:X) 1) isOpen_ball
variable {δ : ℝ}

private theorem compress_square (P v : Y) (x e : X) (A : X →L[ℝ] Y) :
    ‖dlsCompressionLinear δ P x v A e‖^2 =
      dlsCompressionFactor δ x ^ 2 * ‖A e‖^2 +
      (4 * δ * dlsCompressionFactor δ x) * (⟪x,e⟫ * ⟪A e, v-P⟫) +
      (4 * δ^2 * ‖v-P‖^2) * ⟪x,e⟫^2 := by
  simp only [dlsCompressionLinear,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,two_smul,innerSL_apply_apply,smul_eq_mul]
  simp only [norm_add_sq_real,norm_smul,real_inner_smul_left,real_inner_smul_right,
    mul_pow,Real.norm_eq_abs,sq_abs]
  ring

private theorem compress_sheet (P v : Y) (x : X) (A : X →L[ℝ] Y) (hA : A x = 0) :
    (∑ j, ‖dlsCompressionLinear δ P x v A (EuclideanSpace.single j 1)‖^2) =
      dlsCompressionFactor δ x ^ 2 * (∑ j, ‖A (EuclideanSpace.single j 1)‖^2) +
      (4 * δ^2 * ‖x‖^2) * ‖v-P‖^2 := by
  have hsq : (∑ j, ⟪x,EuclideanSpace.single j 1⟫^2) = ‖x‖^2 := by
    simpa only [sq,real_inner_comm _ x,ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq]
      using dls_radial_inner_sum x (ContinuousLinearMap.id ℝ X) x
  simp only [compress_square,Finset.sum_add_distrib,← Finset.mul_sum,
    dls_radial_inner_sum,hA,inner_zero_left,hsq]
  ring

/-- Exact tangential and radial contributions for a homogeneous tuple. -/
theorem dls_compression_sheet (P : Y) (x : X) (b : Fin Q → Y)
    (L : Fin Q → X →L[ℝ] Y) (hzero : ∀ i, L i x = 0) :
    dlsSheetEnergy (fun i => dlsCompressionLinear δ P x (b i) (L i)) =
      dlsCompressionFactor δ x ^ 2 * dlsSheetEnergy L +
      (4 * δ^2 * ‖x‖^2) * matchingDist (unorderedTuple b) (Sym.replicate Q P)^2 := by
  have ht : matchingDist (unorderedTuple b) (Sym.replicate Q P)^2 = ∑ i, ‖b i-P‖^2 := by
    change matchingDist (forgetLabels (WithLp.toLp 2 b)) (Sym.replicate Q P)^2 = _
    rw [matchingDist_forgetLabels_replicate,dist_eq_norm,PiLp.norm_sq_eq_of_L2]
    rfl
  unfold dlsSheetEnergy
  rw [ht,Finset.sum_comm,Finset.sum_comm (s:=Finset.univ) (t:=(Finset.univ : Finset (Fin Q))),
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => compress_sheet P _ _ _ (hzero i)

end LeanGeometry.QValued
