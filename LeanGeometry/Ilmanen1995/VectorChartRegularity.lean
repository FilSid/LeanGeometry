module

public import LeanGeometry.Ilmanen1995.DifferentiatedChartHolder
public import LeanGeometry.Ilmanen1995.InteriorChartRegularity
import all LeanGeometry.Ilmanen1995.ChartHolderAlgebra
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.FrozenChartMetric
import all LeanGeometry.Ilmanen1995.DifferentiatedChartHolder
import all LeanGeometry.Ilmanen1995.InteriorChartRegularity
import all LeanGeometry.Ilmanen1995.InteriorChartDifferences
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Scalar and vector forms of the two interior gains -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

open MeasureTheory
open scoped InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {V : Set Plane} {a : ℝ} {u : Plane → ℝ} {G : Plane → E} {n : ℕ}

private theorem projected_coordinates (ho : IsOpen V) (ha : 0 < a) (ha' : a ≤ 1)
    (h : ∀ v : E, HolderOrder V a (fun x ↦ ⟪v,G x⟫_ℝ) n) : HolderOrder V a G n := by
  let b := stdOrthonormalBasis ℝ E
  have he : G = fun x ↦ ∑ i, ⟪b i,G x⟫_ℝ • b i := funext fun x ↦ by
    simpa only [OrthonormalBasis.repr_apply_apply] using (b.sum_repr (G x)).symm
  have hh (i) : HolderOrder V a (fun x ↦ ⟪b i,G x⟫_ℝ • b i) n :=
    (h (b i)).comp (Φ := fun t : ℝ ↦ t • b i) ho ha ha'
      (fun _ _ ↦ contDiffAt_id.smul contDiffAt_const)
  exact (HolderOrder.sum Finset.univ _ ho ha ha' hh).congr ho (fun x _ ↦ congrFun he x)

private theorem first_gain (ho : IsOpen V) (hu : ContDiffOn ℝ 1 u V)
    (ha : 0 < a) (ha' : a < 1)
    {F : Plane → Plane →L[ℝ] E} (hf : ∀ p ∈ V, FrozenNear u F p (1+a)) :
    HolderOrder V a u 1 := by
  refine HolderOrder.mk_succ (n := 0) ho ha ha'.le hu ?_
  rw [HolderOrder]
  exact fun p hp ↦ (hf p hp).first ha ha'

private theorem second_gain (ho : IsOpen V) (hu : ContDiffOn ℝ 1 u V)
    (ha : 0 < a) (ha' : a < 1)
    {F : Plane → Plane →L[ℝ] E} (hf : ∀ p ∈ V, FrozenNear u F p (2+a)) :
    HolderOrder V a u 2 := by
  have hd := fun p hp ↦ (hf p hp).second ha ha'
  have hh : HolderOrder V a (fderiv ℝ (fderiv ℝ u)) 0 := by
    rw [HolderOrder]
    exact fun p hp ↦ (hd p hp).2
  have hc : ContDiffOn ℝ 1 (fderiv ℝ u) V := by
    rw [show (1:ℕ∞ω) = 0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    exact ⟨fun p hp ↦ (hd p hp).1.self_of_nhds.differentiableWithinAt,by simp,
      hh.classical ho ha ha'.le⟩
  exact HolderOrder.mk_succ (n := 1) ho ha ha'.le hu
    (HolderOrder.mk_succ (n := 0) ho ha ha'.le hc hh)

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
