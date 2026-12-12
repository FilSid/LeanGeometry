module

public import LeanGeometry.GMT.QValued.DLSWeakTrace

/-! # Comparing the two exponents in DLS (2.10)

Read the exponent of the fixed-trace class separately from the exponent
of Definition 2.9. The stated class with exponent two is sequentially closed
under the indicated convergence for p ≥ 2.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Bornology Set
open scoped ENNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {p q : ℝ≥0∞} {E : Type*} [NormedAddCommGroup E]

/-- On a finite-volume domain, lower the integrability exponent without
changing the scalar weak partials or the common majorants. -/
theorem MemMetricSobolev.mono_exponent {U : Set (Source m)} {f : Source m → Sym E Q}
    (hf : MemMetricSobolev U p f) (hu : volume U ≠ ⊤) (hq : 1 ≤ q) (hqp : q ≤ p) :
    MemMetricSobolev U q f := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hu
  obtain ⟨_,ha,b,hb,ht⟩ := hf
  refine ⟨hq,ha,b,fun j => ⟨(hb j).1.mono_exponent hqp,(hb j).2⟩,fun T =>
    ⟨(ht T).1.mono_exponent hqp,fun j => ?_⟩⟩
  obtain ⟨g,hg,hd,hle⟩ := (ht T).2 j
  exact ⟨g,hg.mono_exponent hqp,hd,hle⟩

variable {Ω : Opens (Source (n+1))} [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => Source (n+1)

/-- Proposition 2.10, including the fixed-trace class of (2.10) at q = 2.
The convergence exponent p can be larger than the class exponent q. -/
theorem DLSWeakConvergence.fixed_trace_of_le
    {u : ℕ → X → Sym E Q} {f a : X → Sym E Q}
    (hl : DLSWeakConvergence Ω p u f) (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (hp : 1 < p) (hq : 1 ≤ q) (hqp : q ≤ p)
    (ha : ∀ k, HasSobolevTraceAt Ω q (u k) a) :
    MemMetricSobolev Ω q f ∧ HasSobolevTraceAt Ω q f a := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  have htr (k : ℕ) : HasSobolevTraceAt Ω p (u k) a := by
    obtain ⟨c,hc,_⟩ := h.trace_exists_at hb (hl.1 k)
    exact hc.congr_boundary (boundary_ae_eq_iff_probes.mpr fun T =>
      (hc.2.2 T).unique ((ha k).2.2 T))
  have ht := hl.trace_closed h hb hp htr
  exact ⟨hl.2.1.mono_exponent hb.measure_lt_top.ne hq hqp,(ha 0).1,(ha 0).2.1,ht.2.2⟩

/-- Proposition 2.10 for the printed class with exponent two and p ≥ 2. -/
theorem dls_proposition_2_10_mixed
    {u : ℕ → X → Sym E Q} {f a : X → Sym E Q}
    (hl : DLSWeakConvergence Ω p u f) (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (hp : 2 ≤ p)
    (ha : ∀ k, HasSobolevTrace Ω (u k) a) :
    MemMetricSobolev Ω 2 f ∧ HasSobolevTrace Ω f a :=
  hl.fixed_trace_of_le h hb ((show (1:ℝ≥0∞) < 2 by norm_num).trans_le hp) (by norm_num) hp ha

end LeanGeometry.QValued
