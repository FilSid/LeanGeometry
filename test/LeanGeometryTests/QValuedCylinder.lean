module

import LeanGeometry.GMT.QValued.DLSCylinderMinimizing
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedCylinder
open LeanGeometry.QValued TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped Topology
attribute [local instance] matchingMetric
variable {m n Q : ℕ} {f : Source m → Sym (Source n) Q} {g : Source (m+1) → Sym (Source n) Q}
  {a b : ℝ} {U : Opens (Source m)}
local notation "X" => Source m
local notation "Y" => Source (m+1)
local notation "Z" => Sym (Source n) Q
local notation "C" => (dlsCylCons (m:=m))
example (hab : a ≤ b) (hU : IsBounded (U : Set X)) {D : ℝ}
    (h : HasDirichletEnergy U f D) :
    HasDirichletEnergy (dlsCylinder a b U) (dlsCylLift f) ((b-a)*D) := h.cylLift hab hU
example (hU : IsBounded (U : Set X))
    (h : MemMetricSobolev (dlsCylinder 0 1 U) 2 (dlsCylLift f)) : MemMetricSobolev U 2 f :=
  MemMetricSobolev.of_cylLift hU h
variable [NeZero Q] [NeZero n]
example (hm : ∀ Ω : Opens Y, IsBounded (Ω : Set Y) → IsDirMinimizing Ω (dlsCylLift f))
    (U : Opens X) (hU : IsBounded (U : Set X)) : IsDirMinimizing U f :=
  dls_cylinder_minimizing hm U hU
local notation "z₀" => ((1/2:ℝ) • EuclideanSpace.single 0 1 : Y)
example {α : ℝ}
    (hmin : IsDirMinimizing ⟨ball (0:Y) 1,isOpen_ball⟩ g)
    (hc : ContinuousOn g (ball (0:Y) 1)) (hh : IsDLSHomogeneous g 0 1 α)
    (hD : 0 < dlsBallEnergy g 0 1) (hz : g z₀ = Sym.replicate Q 0) :
    ∃ β : ℝ, 0 < β ∧ HasDLSBlowupLimit g z₀ β ∧
      ∀ (r : ℕ → ℝ) (h : Y → Z), Tendsto r atTop (𝓝[>] (0:ℝ)) →
        TendstoLocallyUniformly (fun j => dlsBlowup g z₀ (r j)) h atTop →
        IsDLSTangent h β ∧ (∀ s : ℝ, h (s • EuclideanSpace.single 0 1) = Sym.replicate Q 0) ∧
          (∀ (s : ℝ) (x : X), h (C (s,x)) = dlsCylBase h x) ∧
          ∀ U : Opens X, IsBounded (U : Set X) → IsDirMinimizing U (dlsCylBase h) :=
  dls_lemma_3_24 hmin hc hh hD hz

assert_no_sorry LeanGeometry.QValued.dlsCylCons
assert_no_sorry LeanGeometry.QValued.dlsCylinder
assert_no_sorry LeanGeometry.QValued.dlsCylCons_zero
assert_no_sorry LeanGeometry.QValued.dlsCylCons_succ
assert_no_sorry LeanGeometry.QValued.dlsCylCons_axis
assert_no_sorry LeanGeometry.QValued.dlsCylCons_transverse
assert_no_sorry LeanGeometry.QValued.dlsCylCons_split
assert_no_sorry LeanGeometry.QValued.dlsCylCons_mem
assert_no_sorry LeanGeometry.QValued.dlsCylinder_bounded
assert_no_sorry LeanGeometry.QValued.dlsCylCons_emb
assert_no_sorry LeanGeometry.QValued.dlsCylCons_mp
assert_no_sorry LeanGeometry.QValued.dlsCylLift
assert_no_sorry LeanGeometry.QValued.dlsCylLift_cons
assert_no_sorry LeanGeometry.QValued.dlsCylCons_mp_symm
assert_no_sorry LeanGeometry.QValued.dlsCylLift_memLp
assert_no_sorry LeanGeometry.QValued.dlsCylLift_ae
assert_no_sorry LeanGeometry.QValued.dlsCylLift_integral
assert_no_sorry LeanGeometry.QValued.dlsCylLift_weak_axis
assert_no_sorry LeanGeometry.QValued.IsWeakPartial.cylLift
assert_no_sorry LeanGeometry.QValued.MemMetricSobolev.cylLift
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.cylLift
assert_no_sorry LeanGeometry.QValued.dlsCylWeight
assert_no_sorry LeanGeometry.QValued.dlsCylWeight_smooth
assert_no_sorry LeanGeometry.QValued.dlsCylWeight_support
assert_no_sorry LeanGeometry.QValued.dlsCylWeight_compact
assert_no_sorry LeanGeometry.QValued.dlsCylWeight_integral
assert_no_sorry LeanGeometry.QValued.dlsCylAverage
assert_no_sorry LeanGeometry.QValued.dlsCylAverage_lift
assert_no_sorry LeanGeometry.QValued.dlsCylAverage_product
assert_no_sorry LeanGeometry.QValued.dlsCylAverage_memLp
assert_no_sorry LeanGeometry.QValued.dlsCylAverage_le
assert_no_sorry LeanGeometry.QValued.IsWeakPartial.cylAverage
assert_no_sorry LeanGeometry.QValued.MemMetricSobolev.of_cylLift
assert_no_sorry LeanGeometry.QValued.dlsCylinder_mono
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.cylSplit
assert_no_sorry LeanGeometry.QValued.dlsCylCons_shift
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.cylShift
assert_no_sorry LeanGeometry.QValued.dlsCylBlend
assert_no_sorry LeanGeometry.QValued.dlsCylBlend_sobolev
assert_no_sorry LeanGeometry.QValued.dlsCylBlend_middle
assert_no_sorry LeanGeometry.QValued.dlsCylBlend_bottom
assert_no_sorry LeanGeometry.QValued.dlsCylBlend_top
assert_no_sorry LeanGeometry.QValued.dlsCylBlend_trace
assert_no_sorry LeanGeometry.QValued.dlsCylBlend_energy
assert_no_sorry LeanGeometry.QValued.dls_cylinder_comparison
assert_no_sorry LeanGeometry.QValued.dls_cylinder_minimizing
assert_no_sorry LeanGeometry.QValued.dlsCylBase
assert_no_sorry LeanGeometry.QValued.dls_axis_reduction
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_24

end LeanGeometryTests.QValuedCylinder
