module

import LeanGeometry.Bridges.Kahler.DirectImageIntegral
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Function MeasureTheory Set
open scoped ContDiff Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Type*} [TopologicalSpace X]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [ChartedSpace A X]
    {f : E → X → F} {U : Set E} {y : E}

example : IsSmoothFamilyOn A f U ↔ ∀ y ∈ U, ∀ (e : ↥(atlas A X)) z, z ∈ e.val.target →
    ContDiffAt ℝ ∞ (fun p : E × A ↦ f p.1 (e.val.symm p.2)) (y,z) := Iff.rfl

example (hf : IsSmoothFamilyOn A f U) (hy : y ∈ U) (x : X) :
    ContDiffAt ℝ ∞ (fun b ↦ f b x) y :=
  hf.contDiffAt hy x

example (hf : IsSmoothFamilyOn A f U) :
    ContinuousOn (uncurry f) (U ×ˢ univ) :=
  hf.continuousOn

example (hf : IsSmoothFamilyOn A f U) (hy : y ∈ U) : Continuous (f y) :=
  hf.continuous hy

example (hf : IsSmoothFamilyOn A f U) (hU : IsOpen U) :
    IsSmoothFamilyOn A (fun b x ↦ fderiv ℝ (fun t ↦ f t x) b) U :=
  hf.fderiv_left hU

variable [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]

example (hf : IsSmoothFamilyOn A f U) (hU : IsOpen U) (hy : y ∈ U) :
    HasFDerivAt (fun t ↦ ∫ x, f t x ∂μ) (∫ x, fderiv ℝ (fun t ↦ f t x) y ∂μ) y :=
  hf.hasFDerivAt_integral μ hU hy

example (hf : IsSmoothFamilyOn A f U) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (fun t ↦ ∫ x, f t x ∂μ) U :=
  hf.contDiffOn_integral μ hU

assert_no_sorry LeanGeometry.Kahler.IsSmoothFamilyOn
assert_no_sorry LeanGeometry.Kahler.IsSmoothFamilyOn.contDiffAt
assert_no_sorry LeanGeometry.Kahler.IsSmoothFamilyOn.continuousOn
assert_no_sorry LeanGeometry.Kahler.IsSmoothFamilyOn.continuous
assert_no_sorry LeanGeometry.Kahler.IsSmoothFamilyOn.fderiv_left
assert_no_sorry LeanGeometry.Kahler.IsSmoothFamilyOn.hasFDerivAt_integral
assert_no_sorry LeanGeometry.Kahler.IsSmoothFamilyOn.contDiffOn_integral
