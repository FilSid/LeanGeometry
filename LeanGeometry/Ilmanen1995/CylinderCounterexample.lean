module

public import LeanGeometry.Ilmanen1995.CylinderZoom
public import LeanGeometry.Ilmanen1995.CylinderArea
public import LeanGeometry.Ilmanen1995.CylinderMCF
public import LeanGeometry.Ilmanen1995.CylinderSingular
import LeanGeometry.Ilmanen1995.FlatPlaneBlowup

/-! # A counterexample to the two misprints of Theorem 1, Ilmanen (1995)

Use the round shrinking cylinder in ℝ³ up to its first singular time T = 1.
Even a single path on these slices cannot be differentiable through T.
The failures are independent: omitting πr² from the density denominator
invalidates (ii), and selecting rescaled times tending to +1 in (iii)
would require evaluating slices outside the domain in (3).
-/

namespace LeanGeometry.Ilmanen1995.ShrinkingCylinder

open MeasureTheory Set Function Filter Metric
open scoped Manifold ContDiff ENNReal Topology
local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "IP" => 𝓘(ℝ, P)
local notation "IE" => 𝓘(ℝ, E)
local notation "IR" => 𝓘(ℝ, ℝ)

private theorem area_init (z : E) (r : ℝ) (hr : 0 < r) :
    (∫⁻ w in ball z r, (Nat.card ↥((fun x ↦ flow (0,x)) ⁻¹' {w}) : ℝ≥0∞) ∂μHE[2]) ≤
      ENNReal.ofReal (8 * Real.pi * r^2) := by
  rw [show (fun x ↦ flow (0,x)) = slice (radius 0) by rfl]
  exact initial_bound (radius_pos zero_lt_one) z r hr

private theorem imm (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) :
    ∀ x, Injective (mfderiv IP IE (fun w ↦ flow (s,w)) x) := by
  rw [show (fun x ↦ flow (s,x)) = slice (radius s) by rfl]
  exact immersion (radius_pos hs.2)

private theorem vel (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) :
    ∀ x, HasDerivAt (fun u ↦ flow (u,x))
      (materialImmersionMeanCurvature (fun w ↦ flow (s,w)) x) s := by
  rw [show (fun x ↦ flow (s,x)) = slice (radius s) by rfl]
  exact velocity hs.2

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
        ENNReal.ofReal (8 * Real.pi * r^2)) ∧
    materialTwiceCappedGenus ∞ (univ : Set M) = 0 ∧
    (¬ ∃ G : ℝ × M → E, EqOn G flow (Ico (0:ℝ) 1 ×ˢ univ) ∧
      ContMDiffOn ((IR).prod IP) IE ∞ G (Icc (0:ℝ) 1 ×ˢ univ)) ∧
    IsWeakAreaBlowupAt (Ico 0 1) slices 0 1 limitMass ∧
    (∀ p : M, flow (0,p) ∈ (limitMass (-1)).support ∧
      Tendsto (fun r ↦ (limitMass (-1)).real (ball (flow (0,p)) r) / (Real.pi * r^2))
        (𝓝[>] (0:ℝ)) (𝓝 1) ∧
      Tendsto (fun r ↦ limitMass (-1) (ball (flow (0,p)) r)) (𝓝[>] (0:ℝ)) (𝓝 0)) ∧
    (∀ Q : Set E, IsDiscrete Q → ∀ (X : Type*) (f : X → E), (limitMass (-1)).support ⊆ range f →
      ¬ ∀ z ∈ (limitMass (-1)).support \ Q,
        Tendsto (fun r ↦ limitMass (-1) (ball z r)) (𝓝[>] (0:ℝ)) (𝓝 ((f ⁻¹' {z}).encard : ℝ≥0∞))) ∧
    ∃ k : ℕ → ℝ, (∀ n, 0 < k n) ∧ Tendsto k atTop (𝓝 0) ∧
      (∀ s < 0, (limitMass s).Regular ∧
        VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale 0 1 (k n) slices s) atTop (limitMass s)) ∧
      ¬ ∃ (j : ℕ → ℕ) (t : ℕ → ℝ), Tendsto t atTop (𝓝 1) ∧
        (∀ᶠ n in atTop, t n ∈ Ico (-1 / k (j n)^2) 0) := by
  obtain ⟨k,hp,hz,hk⟩ := blowup
  exact ⟨smooth, imm, fun _ hs ↦ proper (radius_pos hs.2), vel,
    area_init, genus, no_extension, blowup,
    fun p ↦ ⟨mem_support p, normalized_density p, raw_mass_limit p⟩,
    fun Q hQ _ f hf ↦ not_raw_multiplicity Q hQ f hf,
    k, hp, hz, fun s hs ↦ ⟨(hk s hs).1, (hk s hs).2.2.2⟩, StationaryPlane.not_positive_time 1 k⟩

end LeanGeometry.Ilmanen1995.ShrinkingCylinder
