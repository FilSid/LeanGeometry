module

public import LeanGeometry.GMT.QValued.DLSStationarity
public import LeanGeometry.GMT.QValued.DLSSphereEnergy
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Tangential test fields on concentric spheres

The coordinate vector projected tangentially and multiplied by the
squared radius extends smoothly through the center. Its divergence is
linear, and radial test derivatives cancel identically.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric Bornology
open scoped Topology ContDiff RealInnerProductSpace ENNReal

variable {m : ℕ} {x : Source m} {r R : ℝ}
local notation "X" => Source m
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "e" => fun j : Fin m => EuclideanSpace.single j (1:ℝ)

/-- Squared radius times the tangential projection. -/
@[expose] def dlsSliceField (x : X) (j : Fin m) (y : X) : X :=
  ‖y-x‖^2 • e j - (y-x) j • (y-x)

theorem dlsSliceField_smooth (x : X) (j : Fin m) :
    ContDiff ℝ ∞ (dlsSliceField x j) := by
  have h : ContDiff ℝ ∞ (fun y => y-x) := contDiff_id.sub contDiff_const
  have hc : ContDiff ℝ ∞ (fun y => (y-x) j) :=
    (EuclideanSpace.proj j : X →L[ℝ] ℝ).contDiff.comp h
  exact ((h.norm_sq ℝ).smul contDiff_const).sub (hc.smul h)

theorem dlsSliceField_polar (x : X) (j : Fin m) (r : ℝ) (θ : S) :
    dlsSliceField x j (x + r • (θ:X)) = r^2 • dlsSphereVector j θ := by
  simp only [dlsSliceField,dlsSphereVector,add_sub_cancel_left,norm_smul,norm_eq_of_mem_sphere θ,
    mul_one,Real.norm_eq_abs,sq_abs,PiLp.smul_apply,smul_eq_mul,smul_sub,smul_smul]
  rw [show r * (θ:X) j * r = r^2 * (θ:X) j by ring]

theorem dlsSliceField_orthogonal (x y : X) (j : Fin m) :
    ⟪dlsRadialUnit x y,dlsSliceField x j y⟫ = 0 := by
  rw [dlsSliceField,dlsRadialUnit,real_inner_smul_left,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_single_right,RCLike.conj_to_real]
  ring

theorem dls_sum_coord_apply (u : X) (A : X →L[ℝ] ℝ) :
    (∑ k, u k * A (e k)) = A u := by
  have hh := congrArg A ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr u)
  simpa only [map_sum,map_smul,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,
    smul_eq_mul] using hh

private theorem slice_component (x y : X) (j k : Fin m) :
    fderiv ℝ (fun z => dlsSliceField x j z k) y (e k) =
      (if k=j then (y-x) j else 0) - (y-x) j := by
  have hz := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
  have h (l : Fin m) : HasFDerivAt (fun z => (z-x) l) (EuclideanSpace.proj l : X →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj l : X →L[ℝ] ℝ).hasFDerivAt.comp y hz
  have hd := (hz.norm_sq.mul_const (e j k)).sub ((h j).fun_mul (h k))
  simp only [Pi.sub_def,id_eq] at hd
  change fderiv ℝ (fun z => ‖z-x‖^2 * (e j k) - (z-x) j * (z-x) k) y (e k) = _
  rw [hd.fderiv]
  by_cases he : k = j
  · subst k
    simp [EuclideanSpace.inner_single_right,two_mul]
  · simp [he,Ne.symm he]

/-- The divergence term gives the sphere curvature coefficient. -/
theorem dlsSliceField_div (x y : X) (j : Fin m) :
    (∑ k, fderiv ℝ (fun z => dlsSliceField x j z k) y (e k)) =
      -((m:ℝ)-1) * (y-x) j := by
  simp only [slice_component,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end LeanGeometry.QValued
