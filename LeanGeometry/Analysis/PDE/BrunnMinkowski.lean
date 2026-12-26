/-
Adapted by LeanGeometry from the statements and conventions of EllipticRegularityLean
by Scott Armstrong, Tuomo Kuusi and Amélie Loher, Apache-2.0.
Source 1e29da02bcc6e3c2359a5b8e0559e76d02ec4002. See docs/elliptic-integration.md
for the original paths, proof changes and compatibility limits.
-/
module

public import LeanGeometry.Analysis.PDE.PrekopaLeindler
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# Brunn–Minkowski for compact sets in coordinates

Transport the statement of EllipticRegularityLean, Ch1Statements/BrunnMinkowski.lean
at 1e29da02, from Tau Ceti's inequality in a real inner product space.
-/

public section

namespace PDE

open MeasureTheory
open scoped ENNReal Pointwise

/-- The Brunn–Minkowski inequality for nonempty compact sets in real coordinates. -/
theorem brunn_minkowski (d : ℕ) (hd : 0 < d) (A B : Set (Vec d))
    (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    volume A ^ ((1 : ℝ) / d) + volume B ^ ((1 : ℝ) / d) ≤ volume (A + B) ^ ((1 : ℝ) / d) := by
  let e : Vec d ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have vol (S : Set (Vec d)) (hS : IsCompact S) : volume (e '' S) = volume S := by
    rw [show e '' S = e.symm ⁻¹' S from e.toEquiv.image_eq_preimage_symm S]
    exact (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hS.measurableSet.nullMeasurableSet
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    rw [finrank_euclideanSpace_fin]
    exact hd.ne'
  have h := TauCeti.volume_rpow_add_volume_rpow_le hn (hAne.image e) (hBne.image e)
    (hB.image e.continuous).measurableSet.nullMeasurableSet
  simpa only [← Set.image_add e, vol A hA, vol B hB, vol _ (hA.add hB),
    finrank_euclideanSpace_fin, one_div] using h

-- Reuse the transported inequality for the former positive-volume step.
namespace BrunnMinkowskiProof

variable {d : ℕ}

theorem volume_le_add_right {A B : Set (Vec d)} {b : Vec d} (hb : b ∈ B) :
    volume A ≤ volume (A + B) := by
  have h := Set.add_subset_add (Set.Subset.refl A) (Set.singleton_subset_iff.mpr hb)
  simpa using (measure_mono h (μ := volume))

theorem volume_le_add_left {A B : Set (Vec d)} {a : Vec d} (ha : a ∈ A) :
    volume B ≤ volume (A + B) := by
  rw [add_comm]
  exact volume_le_add_right ha

theorem inv_pow_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    (α / (α + β))⁻¹ ^ n * α ^ n = (α + β) ^ n := by
  have _ := hβ
  rw [← mul_pow, inv_div, div_mul_cancel₀ _ hα.ne']

theorem brunn_minkowski_pos (hd : 0 < d) {A B : Set (Vec d)} (hA : IsCompact A)
    (hB : IsCompact B) (hA0 : volume A ≠ 0) (hB0 : volume B ≠ 0) :
    volume A ^ ((1 : ℝ) / d) + volume B ^ ((1 : ℝ) / d) ≤ volume (A + B) ^ ((1 : ℝ) / d) :=
  brunn_minkowski d hd A B hA hB (nonempty_of_measure_ne_zero hA0)
    (nonempty_of_measure_ne_zero hB0)

theorem result (d : ℕ) (hd : 0 < d) (A B : Set (Vec d))
    (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    volume A ^ ((1 : ℝ) / d) + volume B ^ ((1 : ℝ) / d) ≤ volume (A + B) ^ ((1 : ℝ) / d) :=
  brunn_minkowski d hd A B hA hB hAne hBne

end BrunnMinkowskiProof
end PDE
