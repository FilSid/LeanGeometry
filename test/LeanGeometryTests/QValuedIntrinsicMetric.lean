module

import LeanGeometry.GMT.QValued.DLSIntrinsicMetric
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedIntrinsicMetric
open LeanGeometry.QValued MeasureTheory Set Filter Topology
open scoped ENNReal
attribute [local instance] matchingMetric
variable {m n Q : ℕ} {Ω : Set (Source m)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {T : ℕ → Sym (Source n) Q} {f g : Source m → Sym (Source n) Q}
  {u v : DLSProbeData Ω p}

example (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hT : DenseRange T)
    (hf : MemMetricSobolev Ω p f) :
    ∃! w : DLSIntrinsicSobolev Ω p T, RepresentsDLSMap T f w.val := by
  obtain ⟨w,hw⟩ := hf.exists_probeData hbd T
  exact ⟨⟨w,f,hw⟩,hw,fun v hv => Subtype.ext ((hv.eq_iff hw hΩ hbd hT).mpr EventuallyEq.rfl)⟩

example (hT : DenseRange T) (hf : RepresentsDLSMap T f u) (hg : RepresentsDLSMap T g v) :
    dist u v = (eLpNorm (fun x => matchingDist (f x) (g x)) p (volume.restrict Ω)).toReal +
      ∑ j, (eLpNorm (fun x => ⨆ i, |(u (some j)).entry i x - (v (some j)).entry i x|)
        p (volume.restrict Ω)).toReal :=
  hf.dist_eq hg hT

example (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hT : DenseRange T)
    (hf : RepresentsDLSMap T f u) {b : Fin m → Source m → ℝ}
    (hb : IsLeastSobolevBound Ω p f b) :
    (dlsDerivativeSize u : Source m → ℝ) =ᵐ[volume.restrict Ω]
      fun x => Real.sqrt (∑ j, (b j x)^2) :=
  hf.derivativeSize_eq hΩ hbd hT hb

example (hbd : Bornology.IsBounded Ω) (hT : DenseRange T) :
    CompleteSpace (DLSIntrinsicSobolev Ω p T) ∧
      ∀ (w : ℕ → DLSIntrinsicSobolev Ω p T) (z : DLSIntrinsicSobolev Ω p T),
        Tendsto w atTop (𝓝 z) →
        Tendsto (fun k => dlsDerivativeSize (w k).val) atTop (𝓝 (dlsDerivativeSize z.val)) :=
  dls_proposition_4_3 hbd hT

example (hbd : Bornology.IsBounded Ω) (hT : DenseRange T) :
    CompleteSpace (DLSIntrinsicSobolev Ω 1 T) ∧ CompleteSpace (DLSIntrinsicSobolev Ω ∞ T) :=
  ⟨dls_intrinsic_complete hbd hT,dls_intrinsic_complete hbd hT⟩

assert_no_sorry LeanGeometry.QValued.DLSProbeRow
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.ofBound
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.envelope
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.envelope_ae
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.entry_le
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.envelope_le
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.envelope_nonneg
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.gap
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.entry_sub_le
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.gap_le
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.gap_nonneg
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.gap_comm
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.gap_triangle
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.envelope_sub_le
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.entry_sub_le_ae
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.gap_ae
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.dist_eq
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.entry_lipschitz
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.gap_lipschitz
assert_no_sorry LeanGeometry.QValued.DLSProbeData
assert_no_sorry LeanGeometry.QValued.RepresentsDLSMap
assert_no_sorry LeanGeometry.QValued.DLSIntrinsicSobolev
assert_no_sorry LeanGeometry.QValued.IsWeakPartial.congr_ae
assert_no_sorry LeanGeometry.QValued.MemMetricSobolev.exists_probeData
assert_no_sorry LeanGeometry.QValued.RepresentsDLSMap.value_gap
assert_no_sorry LeanGeometry.QValued.RepresentsDLSMap.least
assert_no_sorry LeanGeometry.QValued.RepresentsDLSMap.eq_iff
assert_no_sorry LeanGeometry.QValued.dls_probeData_dist
assert_no_sorry LeanGeometry.QValued.RepresentsDLSMap.dist_eq
assert_no_sorry LeanGeometry.QValued.dlsDerivativeSize
assert_no_sorry LeanGeometry.QValued.RepresentsDLSMap.derivativeSize_eq
assert_no_sorry LeanGeometry.QValued.dls_derivativeSize_lipschitz
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_3
assert_no_sorry LeanGeometry.QValued.dls_weak_partial_closed_lp
assert_no_sorry LeanGeometry.QValued.dls_intrinsic_closed
assert_no_sorry LeanGeometry.QValued.dls_intrinsic_complete
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.instMetricSpace
assert_no_sorry LeanGeometry.QValued.DLSProbeRow.instCompleteSpace

end LeanGeometryTests.QValuedIntrinsicMetric
