module

public import LeanGeometry.GMT.QValued.DLSTraceChartGeometry
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import LeanGeometry.GMT.QValued.DLSEmbedExtension
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness

/-! # Scalar Rellich compactness without a trace constraint

Restriction from the whole space is a continuous linear surjection by
the extension theorem, hence open. The local Rellich theorem for the
restriction thus yields compactness on the full Sobolev space of the
bounded domain, without any condition on the trace.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter TauCeti Set
open scoped Topology

/-- The embedding of the full scalar Sobolev space into Lᵖ (1 ≤ p < ∞) is compact on
a bounded domain with boundary charts. In particular this applies to a
bounded Lipschitz open set by `IsDLSLipschitzDomain.charts`. -/
theorem dls_isCompactOperator_valueL_all {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {n : ℕ} {Ω : Opens (Source (n+1))}
    (hb : Bornology.IsBounded (Ω : Set (Source (n+1)))) (h : HasDLSBoundaryCharts Ω) :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := p)) := by
  let R : W1p volume (⊤ : Opens (Source (n+1))) p →L[ℝ] W1p volume Ω p := W1p.restrictL le_top
  have ho : IsOpenMap R := R.isOpenMap (dls_w1p_extension_all hb h)
  have hc : IsCompactOperator (W1p.valueL.comp R) :=
    W1p.isCompactOperator_valueL_restrictL (Omega := ⊤) (V := Ω) hp
      hb.isCompact_closure (by simp)
  obtain ⟨K,hK,hu⟩ := hc
  change R ⁻¹' (W1p.valueL ⁻¹' K) ∈ 𝓝 0 at hu
  have hi := ho.image_mem_nhds hu
  rw [map_zero] at hi
  exact ⟨K,hK,mem_of_superset hi (image_preimage_subset _ _)⟩

/-- The embedding of the full scalar Sobolev space into L² is compact on
a bounded domain with boundary charts. In particular this applies to a
bounded Lipschitz open set by `IsDLSLipschitzDomain.charts`. -/
theorem dls_isCompactOperator_valueL {n : ℕ} {Ω : Opens (Source (n+1))}
    (hb : Bornology.IsBounded (Ω : Set (Source (n+1)))) (h : HasDLSBoundaryCharts Ω) :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
  dls_isCompactOperator_valueL_all (by simp) hb h

end LeanGeometry.QValued
