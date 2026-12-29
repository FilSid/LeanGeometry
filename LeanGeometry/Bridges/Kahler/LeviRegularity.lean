module

public import LeanGeometry.Bridges.Kahler.LeviSum
public import LeanGeometry.Geometry.Kahler.LeviCoefficients
import LeanGeometry.Bridges.Kahler.LeviElliptic

/-! # Regularity from a constant contracted weak Levi form

The continuous representative is already fixed before the elliptic
argument, and only the trace of the Hermitian field is prescribed
almost everywhere. No derivatives of the measurable coefficients of
the weak Hessian occur in the equation.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory TopologicalSpace Matrix
open scoped Distributions ContDiff ComplexOrder

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "q" => euclideanModelEquiv n
variable {U : Opens (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℝ}

/-- The continuous potential is smooth when its weak Levi matrix
has constant trace against a smooth positive definite field. -/
theorem contDiffOn_of_weakLevi_trace (hf : ContinuousOn f U)
    (A H : E → M) (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) U)
    (hp : ∀ x ∈ U, (A x).PosDef) {b : ℝ}
    (ht : ∀ᵐ x ∂volume.restrict U, (H x).IsHermitian ∧ (A x * H x).trace.re = b)
    (hw : ∀ u : V, let L := fun x ↦ 2 * (star u ⬝ᵥ (H x *ᵥ u)).re
      LocallyIntegrableOn L U volume ∧ ∀ φ : 𝓓(U, ℝ),
        (∫ x, weakLevi φ (q u) x * f x) = ∫ x, φ x * L x) :
    ContDiffOn ℝ ∞ f U := by
  intro z hz
  obtain ⟨W, v, c, hz', hW, hc, hv⟩ := exists_levi_coefficients A ha hp hz
  let L := fun i x ↦ 2 * (star (v i) ⬝ᵥ (H x *ᵥ v i)).re
  have hs : ∀ᵐ x ∂volume.restrict W, ∑ i, c i x * L i x = 2 * b := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hW ht,
      ae_restrict_mem W.isOpen.measurableSet] with x hx hxW
    have hr := (hv x hxW).1 (H x) hx.1
    rw [← hx.2, ← hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
  -- The directional weak tests use twice the Hermitian pairing.
  have he := levi_distribution_sum hW hf (fun i ↦ q (v i)) L
    (fun i ↦ (hw (v i)).1) (fun i ↦ (hw (v i)).2) c hs
  have hh := contDiffOn_of_levi_distribution_sum (U := W) (ι := Fin n × Fin n × Fin 4)
    (b := 2 * b) (hf.mono hW) (fun i ↦ q (v i)) c hc
    (fun x hx ↦ (hv x hx).2) he
  exact (hh.contDiffAt (W.isOpen.mem_nhds hz')).contDiffWithinAt

end LeanGeometry.Kahler
