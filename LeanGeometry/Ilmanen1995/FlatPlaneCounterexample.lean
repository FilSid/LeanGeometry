module

public import LeanGeometry.Ilmanen1995.FlatPlaneBlowup
public import LeanGeometry.Ilmanen1995.PlanarGenus

/-! # A counterexample to the two misprints of Theorem 1, Ilmanen (1995)

Use the regular observation endpoint T = 1 of the stationary plane in ℝ³.
The hypotheses are those on pp. 3 and 20. No singularity at T is claimed.
The failures are independent: omitting πr² from the density denominator
invalidates (ii), and selecting rescaled times tending to +1 in (iii)
would require evaluating slices outside the domain in (3).
-/

namespace LeanGeometry.Ilmanen1995.StationaryPlane

open MeasureTheory Set Function Filter Metric
open scoped Manifold ContDiff ENNReal Topology
local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "IP" => 𝓘(ℝ, P)
local notation "IE" => 𝓘(ℝ, E)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- Every assumption and both obstructions for the same material flow,
blowup sequence, and weak limit. -/
public theorem theorem1_printed_counterexample :
    ContMDiffOn ((IR).prod IP) IE ∞ flow (Ico (0:ℝ) 1 ×ˢ univ) ∧
    (∀ s ∈ Ico (0:ℝ) 1, ∀ x, Injective (mfderiv IP IE (fun w ↦ flow (s,w)) x)) ∧
    (∀ s ∈ Ico (0:ℝ) 1, IsProperMap (fun x ↦ flow (s,x))) ∧
    (∀ s ∈ Ico (0:ℝ) 1, ∀ x, HasDerivAt (fun u ↦ flow (u,x))
      (materialImmersionMeanCurvature (fun w ↦ flow (s,w)) x) s) ∧
    (∀ z : E, ∀ r > 0,
      (∫⁻ w in ball z r, (Nat.card ↥((fun x ↦ flow (0,x)) ⁻¹' {w}) : ℝ≥0∞) ∂μHE[2]) ≤
        ENNReal.ofReal (1 * Real.pi * r^2)) ∧
    materialTwiceCappedGenus ∞ (univ : Set P) = 0 ∧
    IsWeakAreaBlowupAt (Ico 0 1) slices 0 1 (fun _ ↦ mass) ∧
    HasGaussianBlowupDensity slices 0 1 (fun _ ↦ mass) 1 ∧
    (∀ p : P, inclusion p ∈ mass.support ∧
      Tendsto (fun r ↦ mass.real (ball (inclusion p) r) / (Real.pi * r^2))
        (𝓝[>] (0:ℝ)) (𝓝 1) ∧
      Tendsto (fun r ↦ mass (ball (inclusion p) r)) (𝓝[>] (0:ℝ)) (𝓝 0)) ∧
    (∀ Q : Set E, IsDiscrete Q → ∀ (X : Type*) (f : X → E), mass.support ⊆ range f →
      ¬ ∀ z ∈ mass.support \ Q,
        Tendsto (fun r ↦ mass (ball z r)) (𝓝[>] (0:ℝ)) (𝓝 ((f ⁻¹' {z}).encard : ℝ≥0∞))) ∧
    ∃ k : ℕ → ℝ, (∀ n, 0 < k n) ∧ Tendsto k atTop (𝓝 0) ∧
      (∀ s < 0, mass.Regular ∧
        VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale 0 1 (k n) slices s) atTop mass) ∧
      ¬ ∃ (j : ℕ → ℕ) (t : ℕ → ℝ), Tendsto t atTop (𝓝 1) ∧
        (∀ᶠ n in atTop, t n ∈ Ico (-1 / k (j n)^2) 0) := by
  obtain ⟨k,hp,hz,hk⟩ := blowup
  exact ⟨smooth, fun _ _ ↦ immersion, fun _ _ ↦ proper, fun s _ ↦ stationary s,
    initial_bound, materialTwiceCappedGenus_plane (by simp) _, blowup, gaussian_density,
    fun p ↦ ⟨mem_support p, normalized_density p, raw_mass_limit p⟩,
    fun Q hQ _ f hf ↦ not_raw_multiplicity Q hQ f hf,
    k, hp, hz, fun s hs ↦ ⟨(hk s hs).1, (hk s hs).2.2.2⟩, not_positive_time 1 k⟩

end LeanGeometry.Ilmanen1995.StationaryPlane
