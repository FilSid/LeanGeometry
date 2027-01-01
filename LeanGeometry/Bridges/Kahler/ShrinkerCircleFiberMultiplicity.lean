module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranch
public import LeanGeometry.Geometry.Complex.LinearStabilizerMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FieldSimp

/-! # Fiber multiplicity on an invariant chart of the circle reduction

A fiber in the whole transverse domain is a single orbit of the chart group.
Counting its points normalizes the multiplicity at a generic branch point.
This calculation does not identify a pushforward of currents.
-/

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction MeasureTheory
open scoped Manifold ContDiff

section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)

/-- The fiber in the full invariant domain is exactly one orbit. -/
public theorem card_proj_fiber_mul_card_stabilizer {z : E} (hz : z ∈ C.U) :
    Nat.card {y : E // y ∈ C.U ∧ C.proj y = C.proj z} * Nat.card ((σ).stabilizer z) =
      Nat.card H := by
  let A : MulAction H E := linearSliceAction C.ρ
  let : SMul H E := A.toSMul
  have he : {y : E // y ∈ C.U ∧ C.proj y = C.proj z} ≃ orbit H z := by
    apply Equiv.subtypeEquivRight
    intro y
    constructor
    · rintro ⟨hy, h⟩
      obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact h)
      obtain ⟨k, -, hk⟩ := (C.smul_eq_iff z hz y hy g).mp hg
      exact ⟨k, hk⟩
    · rintro ⟨k, rfl⟩
      exact ⟨C.U.smul_mem' k hz, Quotient.sound (orbitRel_apply.mpr
        ⟨k.val, (C.σ_equivariant z hz k).symm⟩)⟩
  rw [Nat.card_congr he, ← stabilizer_eq_of_linearSliceAction C.ρ (fun _ _ ↦ rfl),
    ← Nat.card_prod]
  exact Nat.card_congr (orbitProdStabilizerEquivGroup H z)

/-- The same count uses the stabilizer of the actual orbit in the circle. -/
public theorem card_proj_fiber_mul_card_orbitStabilizer {z : E} (hz : z ∈ C.U) :
    Nat.card {y : E // y ∈ C.U ∧ C.proj y = C.proj z} *
      Nat.card (orbitStabilizer (C.proj z)) = Nat.card H := by
  rw [C.orbitStabilizer_proj hz, Subgroup.card_map_of_injective (H).subtype_injective]
  exact C.card_proj_fiber_mul_card_stabilizer hz

variable (D : Submodule ℂ (Fin (n - 1) → ℂ))

/-- At the generic stabilizer order, counting all lifts yields the coefficient
of the corresponding branch. -/
public theorem ramification_coeff_of_stabilizer_eq {z : E} (hz : z ∈ C.U)
    (he : (σ).stabilizer z = linearFixingSubgroup C.ρ D) :
    let r := Nat.card (linearFixingSubgroup C.ρ D)
    ((r : ℝ) - 1) * Nat.card {y : E // y ∈ C.U ∧ C.proj y = C.proj z} / Nat.card H =
      1 - 1 / (r : ℝ) := by
  let := C.finite
  intro r
  have h := C.card_proj_fiber_mul_card_stabilizer hz
  rw [he] at h
  have hh : (Nat.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [div_eq_iff hh, ← h, Nat.cast_mul]
  change ((r : ℝ) - 1) * _ = _ * (_ * (r : ℝ))
  field_simp

/-- For any subspace, use its intrinsic Haar measure to count generic fibers. -/
public theorem ae_ramification_coeff [MeasurableSpace D] [BorelSpace D]
    (μ : Measure D) [μ.IsAddHaarMeasure] :
    let r := Nat.card (linearFixingSubgroup C.ρ D)
    ∀ᵐ z ∂μ, z.val ∈ C.U →
      ((r : ℝ) - 1) * Nat.card {y : E // y ∈ C.U ∧ C.proj y = C.proj z.val} / Nat.card H =
        1 - 1 / (r : ℝ) := by
  let := C.finite
  intro r
  filter_upwards [ae_stabilizer_eq_linearFixingSubgroup C.ρ D μ] with z he hz
  exact C.ramification_coeff_of_stabilizer_eq D hz he

/-- Almost everywhere in any tangential coordinates, the normalized count
in the full chart is the branch coefficient. -/
public theorem ae_ramification_coeff_tangent {m : ℕ} (a : D ≃L[ℂ] (Fin m → ℂ)) :
    let r := Nat.card (linearFixingSubgroup C.ρ D)
    ∀ᵐ p : Fin m → ℂ, (a.symm p : E) ∈ C.U →
      ((r : ℝ) - 1) * Nat.card {y : E // y ∈ C.U ∧ C.proj y = C.proj (a.symm p : E)} /
        Nat.card H = 1 - 1 / (r : ℝ) := by
  let μ : Measure D := (MeasureTheory.volume : Measure (Fin m → ℂ)).map a.symm
  let : μ.IsAddHaarMeasure := a.symm.isAddHaarMeasure_map MeasureTheory.volume
  exact ae_of_ae_map a.symm.continuous.measurable.aemeasurable (C.ae_ramification_coeff D μ)

end

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
