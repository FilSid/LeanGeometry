module

public import LeanGeometry.Ilmanen1995.MaterialCutoffPartition
public import LeanGeometry.Ilmanen1995.LocalGaussianMonotonicity
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # A fixed chart partition for the proper Gaussian calculation

A compact time window has one finite material partition that applies to
both the cutoff weight and the flux. Properness is relative to the time
window, so the flow need only be defined there.
-/

namespace LeanGeometry.Ilmanen1995

open Function Huisken1990 Set
open scoped BigOperators ContDiff Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "planeModel" => 𝓘(ℝ, Plane)

/-- The cutoff and flux on a proper compact time window share a finite
chart partition. The coefficients sum to one on a neighborhood of the flux
support, as needed to differentiate the partition in material charts. -/
public theorem exists_material_ecker_partition_of_spacetime_proper
    {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold planeModel ∞ M]
    (F : ℝ × M → E) {b : ℝ}
    (hF : IsProperMap (fun q : Icc (0 : ℝ) b × M ↦ (q.1, F (q.1, q.2))))
    (a : ℕ → OpenPartialHomeomorph M Plane) (hcover : (⋃ j, (a j).source) = univ)
    (hchart : ∀ j, ContMDiffOn planeModel planeModel ∞ (a j).symm (a j).target)
    (p : ℕ → Plane → M) (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (m : ℕ) {R : ℝ} (hR : 0 ≤ R) (T : ℝ) :
    let w (s : ℝ) (x : M) := eckerCutoff m R 0 (F (s,x)) s * backwardGaussian m T (F (s,x)) s
    let Y (s : ℝ) (x : M) := eckerGaussianFlux m R 0 T s (F (s,x))
    ∃ (n : ℕ) (j : Fin n → ℕ) (χ : Fin n → M → ℝ),
      (∀ i, Continuous (χ i)) ∧ (∀ i x, 0 ≤ χ i x) ∧
      (∀ i, HasCompactSupport (χ i)) ∧ (∀ i, tsupport (χ i) ⊆ (a (j i)).source) ∧
      (∀ i l, ContDiffOn ℝ 1 (χ i ∘ p l) (a l).target) ∧
      (∀ s ∈ Icc (0 : ℝ) b, ∀ x ∈ support (w s), ∑ i, χ i x = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) b, ∀ x ∈ support (Y s),
        (fun u ↦ ∑ i, χ i u) =ᶠ[𝓝 x] fun _ ↦ 1) := by
  dsimp only
  let K := Metric.closedBall (0 : E) R
  obtain ⟨n, j, χ, U, hOpen, hTube, hSum, hχ⟩ :=
    exists_material_cutoff_partition_of_spacetime_proper
      (F := fun (s : Icc (0 : ℝ) b) x ↦ F (s,x)) hF isCompact_univ
      (show IsCompact K from isCompact_closedBall (0 : E) R) a hcover hchart
  have hD (i : Fin n) (l : ℕ) : ContDiffOn ℝ 1 (χ i ∘ p l) (a l).target := by
    have hh := (hχ i).2.2.2.1.comp_contMDiffOn (hchart l)
    exact (hh.contDiffOn.of_le (by simp)).congr (fun z hz ↦ congrArg (χ i) (hInv l hz))
  have hRadius (s : ℝ) (x : M) (hx : F (s,x) ∉ K) : R ≤ ‖F (s,x)‖ := by
    exact le_of_lt (lt_of_not_ge (by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx))
  refine ⟨n, j, χ, fun i ↦ (hχ i).2.2.2.1.continuous, fun i ↦ (hχ i).1,
    fun i ↦ (hχ i).2.1, fun i ↦ (hχ i).2.2.1, hD, ?_, ?_⟩
  · intro s hs x hx
    apply hSum x
    refine hTube ⟨s, hs⟩ (mem_univ _) x ?_
    by_contra h
    have hφ := (eckerCutoff_and_gradient_eq_zero_of_radius_le m hR hs.1 (hRadius s x h)).1
    exact hx (by simp only [hφ, zero_mul])
  · intro s hs x hx
    have hxU : x ∈ U := by
      refine hTube ⟨s, hs⟩ (mem_univ _) x ?_
      by_contra h
      exact hx (eckerGaussianFlux_eq_zero_of_radius_le m hR hs.1 (hRadius s x h))
    exact (hOpen.eventually_mem hxU).mono hSum

end LeanGeometry.Ilmanen1995
