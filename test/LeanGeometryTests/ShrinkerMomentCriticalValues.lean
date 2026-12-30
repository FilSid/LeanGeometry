module

import LeanGeometry.Analysis.MomentCriticalValues
import Mathlib.Util.AssertNoSorry

open LeanGeometry TauCeti Set Filter Topology
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] {S : Set X}

example {Y : Type*} [TopologicalSpace Y] {θ : X → Y}
    (hθ : IsProperMap θ) (hS : IsClosed S)
    (hloc : ∀ p ∈ S, ∀ᶠ q in 𝓝[S] p, θ q = θ p) {K : Set Y} (hK : IsCompact K) :
    (θ '' S ∩ K).Finite :=
  finite_image_inter_of_locally_constant hθ hS hloc hK

assert_no_sorry LeanGeometry.finite_image_inter_of_locally_constant

variable {θ : X → ℝ}

example (hθ : IsProperMap θ) (hS : IsClosed S)
    (hloc : ∀ p ∈ S, ∀ᶠ q in 𝓝[S] p, θ q = θ p) (a : ℝ) :
    ∃ b > a, Disjoint (Ioo a b) (θ '' S) :=
  exists_gt_disjoint_Ioo_image_of_locally_constant hθ hS hloc a

assert_no_sorry LeanGeometry.exists_gt_disjoint_Ioo_image_of_locally_constant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

example (c : OpenPartialHomeomorph X E) {p : X} (hp : p ∈ c.source) (hc : c p = 0)
    (Q : E → ℝ) (hQ : ∀ t : ℝ, ∀ v, Q (t • v) = t ^ 2 * Q v)
    (he : ∀ᶠ v in 𝓝 0, θ (c.symm v) - θ p = Q v)
    (hd : ∀ᶠ v in 𝓝 0, c.symm v ∈ S → HasFDerivAt (θ ∘ c.symm) (0 : E →L[ℝ] ℝ) v) :
    ∀ᶠ q in 𝓝[S] p, θ q = θ p :=
  eventuallyEq_of_homogeneous_quadratic θ c hp hc Q hQ he hd

assert_no_sorry LeanGeometry.eventuallyEq_of_homogeneous_quadratic

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [ChartedSpace H X]

example (hθ : MDifferentiable I 𝓘(ℝ) θ) (c : PartialDiffeomorph I 𝓘(ℝ, E) X E ∞)
    {p : X} (hp : p ∈ c.source) (hc : c p = 0)
    (Q : E → ℝ) (hQ : ∀ t : ℝ, ∀ v, Q (t • v) = t ^ 2 * Q v)
    (he : ∀ᶠ v in 𝓝 0, θ (c.symm v) - θ p = Q v) :
    ∀ᶠ q in 𝓝[criticalPoints I θ] p, θ q = θ p :=
  eventuallyEq_on_criticalPoints_of_homogeneous_quadratic hθ c hp hc Q hQ he

assert_no_sorry LeanGeometry.eventuallyEq_on_criticalPoints_of_homogeneous_quadratic

example (hθ : MDifferentiable I 𝓘(ℝ) θ) (c : PartialDiffeomorph I 𝓘(ℝ, E) X E ∞)
    {p : X} (hp : p ∈ c.source) (hc : c p = 0)
    (A : E →L[ℝ] E) (B : E [⋀^Fin 2]→L[ℝ] ℝ)
    (he : ∀ᶠ v in 𝓝 0, θ (c.symm v) = θ p - B ![A v, v] / 2) :
    ∀ᶠ q in 𝓝[criticalPoints I θ] p, θ q = θ p :=
  eventuallyEq_on_criticalPoints_of_darboux hθ c hp hc A B he

assert_no_sorry LeanGeometry.eventuallyEq_on_criticalPoints_of_darboux

variable [IsManifold I 1 X]

example (hθ : IsProperMap θ) (hd : ContMDiff I 𝓘(ℝ) 1 θ)
    (hloc : ∀ p ∈ criticalPoints I θ, ∀ᶠ q in 𝓝[criticalPoints I θ] p, θ q = θ p) (a : ℝ) :
    ∃ b > a, ∀ t ∈ Ioo a b, IsRegularValue I 𝓘(ℝ) θ t :=
  exists_gt_forall_isRegularValue_of_locally_constant hθ hd hloc a

assert_no_sorry LeanGeometry.exists_gt_forall_isRegularValue_of_locally_constant

-- A ball of validity and its linearized infinitesimal action are allowed to
-- vary at each critical point. Zero itself may be a critical value.
example (hθ : IsProperMap θ) (hd : ContMDiff I 𝓘(ℝ) 1 θ)
    (hlocal : ∀ p ∈ criticalPoints I θ, ∃ (c : PartialDiffeomorph I 𝓘(ℝ, E) X E ∞)
      (A : E →L[ℝ] E) (B : E [⋀^Fin 2]→L[ℝ] ℝ), p ∈ c.source ∧ c p = 0 ∧
      ∃ r > 0, ∀ v ∈ Metric.ball 0 r, θ (c.symm v) = θ p - B ![A v, v] / 2) (a b : ℝ) :
    (θ '' criticalPoints I θ ∩ Icc a b).Finite ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ, IsRegularValue I 𝓘(ℝ) θ t := by
  have hloc (p : X) (hp : p ∈ criticalPoints I θ) :
      ∀ᶠ q in 𝓝[criticalPoints I θ] p, θ q = θ p := by
    obtain ⟨c, A, B, hs, hc, r, hr, he⟩ := hlocal p hp
    exact eventuallyEq_on_criticalPoints_of_darboux (hd.mdifferentiable one_ne_zero) c hs hc A B
      (mem_of_superset (Metric.ball_mem_nhds _ hr) he)
  exact ⟨finite_image_inter_of_locally_constant hθ (isClosed_criticalPoints hd) hloc isCompact_Icc,
    exists_gt_forall_isRegularValue_of_locally_constant hθ hd hloc 0⟩
