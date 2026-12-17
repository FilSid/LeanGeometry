module

import LeanGeometry.GMT.QValued
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedMorrey
open LeanGeometry.QValued MeasureTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

example {m n Q : ℕ} {α : ℝ} (hα : 0 < α)
    (f : Source m → Sym (Source n) Q) (b : Fin m → Source m → ℝ) (A : ℝ)
    (hb : IsLeastSobolevBound (ball 0 1) 2 f b)
    (hg : ∀ y ∈ ball (0 : Source m) 1, ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) (1 - ‖y‖)),
      (∫ x in ball y r, ∑ j, (b j x)^2) ≤ A * r ^ ((m : ℝ) - 2 + 2 * α)) :
    ∃ g : Source m → Sym (Source n) Q, f =ᵐ[volume.restrict (ball 0 1)] g ∧
      ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ L : ℝ, 0 ≤ L ∧
        ∀ x ∈ ball (0 : Source m) δ, ∀ y ∈ ball (0 : Source m) δ,
          matchingDist (g x) (g y) ≤ L * Real.sqrt A * dist x y ^ α := by
  obtain ⟨C,hC⟩ := dls_proposition_4_8_corrected.{0} m hα
  obtain ⟨he,hl⟩ := hC f b A hb hg
  exact ⟨dlsEssentialRep f, he, fun δ hd => ⟨C δ,hl δ hd⟩⟩

example {m : ℕ} {α δ : ℝ} (ha : 0 < α) (hd : 0 < δ) (hd' : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n Q : ℕ) (f : Source m → Sym (Source n) Q)
      (b : Fin m → Source m → ℝ) (A : ℝ),
      IsSobolevBound (ball 0 1) 2 f b →
      (∀ y ∈ ball (0 : Source m) 1, ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) (1 - ‖y‖)),
        (∫ x in ball y r, ∑ j, (b j x)^2) ≤ A * r ^ ((m : ℝ) - 2 + 2 * α)) →
      ∀ x ∈ ball (0 : Source m) δ, ∀ y ∈ ball (0 : Source m) δ,
        matchingDist (dlsEssentialRep f x) (dlsEssentialRep f y) ≤
          C * Real.sqrt A * dist x y ^ α := by
  obtain ⟨C,hC,h⟩ := dls_proposition_2_14_corrected.{0} m ha hd hd'
  exact ⟨C,hC,fun _ _ f b A hb hg => (h f b A hb hg).2⟩

example {X : Type*} [MeasurableSpace X] {p : ℝ≥0∞} {μ : Measure X}
    {f : ℕ → X → ℝ} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hb : ∀ᵐ x ∂μ, BddAbove (range fun i => |f i x|)) :
    eLpNorm (fun x => ⨆ i, |f i x|) p μ =
      ⨆ s : DLSProbeSelector X, eLpNorm (fun x => f (s.val x) x) p μ :=
  dls_partition_eLpNorm hf hb

example :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ C : ℝ, 0 ≤ C →
      ∃ (f : Source 2 → Sym ℝ 1) (b : Fin 2 → Source 2 → ℝ),
        MemMetricSobolev (ball 0 1) 2 f ∧ IsLeastSobolevBound (ball 0 1) 2 f b ∧
        (∀ r ∈ Ioc (0 : ℝ) 1, (∫ x in ball 0 r, ∑ j, (b j x)^2) ≤ A * r^2) ∧
        ∀ g : Source 2 → Sym ℝ 1, f =ᵐ[volume.restrict (ball 0 1)] g →
          ¬ (∀ x ∈ ball 0 (3/4), ∀ y ∈ ball 0 (3/4),
            matchingDist (g x) (g y) ≤ C * Real.sqrt A * dist x y) :=
  dls_proposition_4_8_concentric_counterexample

example (C : ℝ) (hC : 0 ≤ C) :
    ∃ α ∈ Ioc (0 : ℝ) 1, ∃ A : ℝ, 0 ≤ A ∧
      ∃ (f : Source 2 → Sym ℝ 1) (b : Fin 2 → Source 2 → ℝ),
        MemMetricSobolev (ball 0 1) 2 f ∧ IsLeastSobolevBound (ball 0 1) 2 f b ∧
        (∀ y ∈ ball (0 : Source 2) 1, ∀ r ∈ Ioo (0 : ℝ) (1-‖y‖),
          (∫ x in ball y r, ∑ j, (b j x)^2) ≤ A * r^(2*α)) ∧
        ∀ g : Source 2 → Sym ℝ 1, f =ᵐ[volume.restrict (ball 0 1)] g →
          ¬ (∀ x ∈ ball 0 (3/4), ∀ y ∈ ball 0 (3/4),
            matchingDist (g x) (g y) ≤ C * Real.sqrt A * dist x y ^ α) :=
  dls_proposition_2_14_uniform_counterexample C hC

assert_no_sorry LeanGeometry.QValued.dls_proposition_2_14_uniform_counterexample
assert_no_sorry LeanGeometry.QValued.DLSProbeSelector
assert_no_sorry LeanGeometry.QValued.dls_partition_eLpNorm
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.gap_partition
assert_no_sorry LeanGeometry.QValued.dls_partition_sum_counterexample
assert_no_sorry LeanGeometry.QValued.dls_morrey_scalar
assert_no_sorry LeanGeometry.QValued.dlsEssentialRep
assert_no_sorry LeanGeometry.QValued.dls_holder_of_dense_probes
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.probe_energy
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_14_corrected
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_8_corrected
assert_no_sorry LeanGeometry.QValued.IsLeastSobolevBound.integral_le_local_lipschitz
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_8_concentric_counterexample

end LeanGeometryTests.QValuedMorrey
