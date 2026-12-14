module

public import LeanGeometry.Ilmanen1995.NativeIntegralCurvature
public import Mathlib.Geometry.Euclidean.Volume.Measure
import all LeanGeometry.Ilmanen1995.SlicewiseNativeGeometry
import LeanGeometry.Ilmanen1995.ImmersedSurfaceAreaMultiplicity

/-! # The area convention for immersed flows in (6) and (7) -/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]

/-- The native Gram area of a proper slice on a Borel set is the
normalized two-dimensional Hausdorff area with each material preimage
counted once. Every fiber is finite, including at self-intersections.
No time regularity outside the given set or flow equation is needed. -/
public theorem smoothFlowArea_eq_lintegral_fiber_card
    (F : ℝ × M → E) {I : Set ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ)) {s : ℝ} (hs : s ∈ I)
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : IsProperMap (fun x ↦ F (s,x))) :
    let X (x : M) := F (s,x)
    let θ (z : E) := (Nat.card ↥(X ⁻¹' {z}) : ℝ≥0∞)
    (∀ z : E, (X ⁻¹' {z}).Finite) ∧ Measurable θ ∧
    ∀ B : Set E, MeasurableSet B →
      smoothFlowArea F hF s (X ⁻¹' B) = ∫⁻ z in B, θ z ∂μHE[2] := by
  intro X θ
  cases isEmpty_or_nonempty M with
  | inl h =>
    have e : θ = fun _ ↦ 0 := by funext z; simp [θ]
    rw [e]
    exact ⟨fun _ ↦ Set.toFinite _,measurable_const,
      fun _ _ ↦ by simp [Measure.eq_zero_of_isEmpty]⟩
  | inr h =>
    obtain ⟨S,hP,_,hμ,_⟩ := exists_native_proper_slice X
      ((contMDiff_nativeFlowSlice hF s hs).of_le (by simp)) hImm hProper _
      (smoothFlowArea_spec F hF hs)
    obtain ⟨hm,he⟩ := S.surfaceVarifoldMass_eq_withDensity_fiber_card
    have hfin := S.finite_position_fiber
    rw [S.surfaceVarifoldMass_eq,hP,hμ] at he
    rw [hP] at hm hfin
    refine ⟨hfin,hm,fun B hB ↦ ?_⟩
    rw [← Measure.map_apply hProper.continuous.measurable hB,he,withDensity_apply _ hB]

end LeanGeometry.Ilmanen1995
