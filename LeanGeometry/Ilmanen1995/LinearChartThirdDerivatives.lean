module

public import LeanGeometry.Ilmanen1995.WeakChartDerivative
import all LeanGeometry.Ilmanen1995.ChartHolderAlgebra
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.FrozenChartMetric
import all LeanGeometry.Ilmanen1995.DifferentiatedChartHolder
import all LeanGeometry.Ilmanen1995.VectorChartRegularity
import all LeanGeometry.Ilmanen1995.InteriorChartRegularity
import all LeanGeometry.Ilmanen1995.InteriorChartDifferences
import all LeanGeometry.Ilmanen1995.FrozenChartEquation
import all LeanGeometry.Ilmanen1995.FrozenChartVariation
import all LeanGeometry.Ilmanen1995.CenteredChartEquation
import all LeanGeometry.Ilmanen1995.CenteredChartEstimates
import all LeanGeometry.Ilmanen1995.CenteredShrinkerVariation
import all LeanGeometry.Ilmanen1995.ShrinkerGraphSecondDerivatives
import all LeanGeometry.Ilmanen1995.StrongChartEquation
import all LeanGeometry.Ilmanen1995.PointwiseShrinkerEquation
import all LeanGeometry.Ilmanen1995.MixedSurfaceVariation
import all LeanGeometry.Geometry.Submanifold.Variation.Chart
import all LeanGeometry.Ilmanen1995.TranslatedSurfaceTest
import all LeanGeometry.Ilmanen1995.WeakChartDerivative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Gaining the third derivative with a Hölder estimate -/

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
local notation "Coeffs" => Fin 2 → Fin 2 → ℝ
local notation "Dual" => Plane →L[ℝ] ℝ

variable {F : Plane → Plane →L[ℝ] E} {q : Plane → ℝ} {b : Plane → Plane → ℝ}
    {x p : Plane} {L : Plane →L[ℝ] E}
variable {S U : Set E} {π₀ : E →L[ℝ] Plane}
open Huisken1990
variable {A : Plane → Coeffs} {f g φ : Plane → ℝ} {v w y : Plane}

private theorem holder_entry (ho : IsOpen V) (ha : 0 < a) (ha' : a ≤ 1)
    (hA : HolderOrder V a A n) (i j : Fin 2) : HolderOrder V a (entry A i j) n :=
  hA.comp (Φ := fun T : Coeffs ↦ T i j) ho ha ha'
    (fun _ _ ↦ by fun_prop)

private theorem holder_force (ho : IsOpen V) (ha : 0 < a) (ha' : a ≤ 1)
    (hA : HolderOrder V a A (n+1)) (hu : HolderOrder V a u (n+2))
    (hf : HolderOrder V a f (n+1)) (v : Plane) : HolderOrder V a (linearForce A u f v) n := by
  have hh (i j : Fin 2) := ((holder_entry ho ha ha' hA i j).direction v).mul
    ((hu.direction (frame j)).direction (frame i)) ho ha ha'
  have hs (i : Fin 2) := HolderOrder.sum Finset.univ _ ho ha ha' (hh i)
  exact (hf.direction v).sub (HolderOrder.sum Finset.univ _ ho ha ha' hs) ho ha ha'

private theorem local_sum {H : Fin 2 → Plane × Plane → ℝ} {z : Plane × Plane}
    (ha : 0 < a) (hh : ∀ i, LocalHolder (H i) z a) :
    LocalHolder (fun y ↦ ∑ i, H i y) z a := by
  simp only [Fin.sum_univ_two]
  exact ((hh 0).pair (hh 1) ha).comp (Φ := fun z : ℝ × ℝ ↦ z.1 + z.2) ha
    (contDiffAt_fst.add contDiffAt_snd)

private theorem holder_linear_source
    (ho : IsOpen V) (ha : 0 < a) (ha' : a ≤ 1)
    (hA : HolderOrder V a A 1) (hu : HolderOrder V a u 2)
    (hf : HolderOrder V a f 1) (v : Plane) (hx : x ∈ V) (hy : y ∈ V) :
    LocalHolder (uncurry (linearSource A u f v)) (x,y) a := by
  have hx' (t : Plane → ℝ) (ht : HolderOrder V a t 0) :
      LocalHolder (fun z : Plane × Plane ↦ t z.1) (x,y) a := by
    rw [HolderOrder] at ht
    exact LocalHolder.pull_linear (f := t) (ContinuousLinearMap.fst ℝ Plane Plane) (ht x hx)
  have hy' (t : Plane → ℝ) (ht : HolderOrder V a t 0) :
      LocalHolder (fun z : Plane × Plane ↦ t z.2) (x,y) a := by
    rw [HolderOrder] at ht
    exact LocalHolder.pull_linear (f := t) (ContinuousLinearMap.snd ℝ Plane Plane) (ht y hy)
  let B (i j : Fin 2) (z : Plane × Plane) :=
    partialAlong (frame i) (entry A i j) z.2 *
      (partial2 u (frame j) v z.2 - partial2 u (frame j) v z.1)
  have hh (i j : Fin 2) : LocalHolder (B i j) (x,y) a := by
    have hd := (hu.direction v).direction (frame j)
    have he := (hy' _ hd).pair (hx' _ hd) ha
    have hd' := hy' _ ((holder_entry ho ha ha' hA i j).direction (frame i))
    exact (hd'.pair he ha).comp (Φ := fun z : ℝ × ℝ × ℝ ↦ z.1 * (z.2.1 - z.2.2))
      ha (by fun_prop)
  have hsum := local_sum (H := fun i z ↦ ∑ j, B i j z) ha
    (fun i ↦ local_sum ha (hh i))
  have hforce := hy' _ (holder_force (n := 0) ho ha ha' hA hu hf v)
  exact (hforce.pair hsum ha).comp (Φ := fun z : ℝ × ℝ ↦ -z.1 - z.2) ha (by fun_prop)

private theorem linear_base_gain
    (ho : IsOpen V) (ha : 0 < a) (ha' : a < 1) (hF : ContinuousOn F V)
    {B : ℝ} (hB : 0 < B) (hl : ∀ x ∈ V, Injective (F x) ∧ ∀ z, ‖z‖ ≤ B*‖F x z‖)
    (hA : HolderOrder V a (metricField F) 1) (hu : HolderOrder V a u 2)
    (hf : HolderOrder V a f 1) (he : EqOn (secondForm (metricField F) u) f V) :
    HolderOrder V a u 3 := by
  rw [HolderOrder]
  refine ⟨hu.c1,fun v ↦ ?_⟩
  have hd := hu.direction v
  have hb (x : Plane) (hx : x ∈ V) :
      ContinuousOn (linearSource (metricField F) u f v x) V := by
    intro y hy
    exact ((holder_linear_source ho ha ha'.le hA hu hf v hx hy).continuousAt ha |>.comp
      (f := fun z ↦ (x,z)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hC : ContDiffOn ℝ 2 u V := by simpa using hu.classical ho ha ha'.le
  have hE := translated_equation ho hC hf.c1 hA.c1 he v hb
  have hh : (fun z ↦ coefficients 1 (F z)) = metricField F := by
    funext z i j
    simp [coefficients,metricField]
  have hc : ContDiffOn ℝ 1 (fun z ↦ coefficients 1 (F z)) V := hh.symm ▸ hA.c1
  refine second_gain ho hd.c1 ha ha' (F := F) ?_
  intro p hp
  have hd' := hd.fderiv_order ho ha ha'.le
  rw [HolderOrder] at hd'
  exact hE.frozen_near ho hd.c1 hc.continuousOn hb hp one_pos continuousAt_const
    (hF.continuousAt (ho.mem_nhds hp)) hB hl one_pos ha ha (by linarith) (by linarith)
    (localHolder_of_c1 (hc.contDiffAt (ho.mem_nhds hp)) one_pos le_rfl) (hd' p hp)
    (holder_linear_source ho ha ha'.le hA hu hf v hp hp)

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
