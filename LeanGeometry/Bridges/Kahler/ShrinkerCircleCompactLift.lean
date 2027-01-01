module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranch
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Maps.Proper.Basic

/-! # Compact lifts in a circle quotient chart

The chart homeomorphism identifies the projection from the invariant
domain with a quotient map by a finite group. In particular, compact
subsets of the orbit chart have compact lifts inside that domain.
-/

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Set
open scoped Manifold ContDiff

private theorem isProperMap_orbitRel_mk (G Y : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] : IsProperMap (Quotient.mk (orbitRel G Y)) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_quot_mk, MulAction.isClosedMap_quotient, ?_⟩
  intro q
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  have he : Quotient.mk (orbitRel G Y) ⁻¹' {Quotient.mk (orbitRel G Y) y} =
      Set.range (fun g : G ↦ g • y) := by
    ext x
    rw [mem_preimage, mem_singleton_iff, Quotient.eq, orbitRel_apply]
    rfl
  rw [he]
  exact isCompact_range (continuous_id.smul continuous_const)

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

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

/-- The full inverse image of a compact subset of the orbit chart is
compact after restriction to the transverse chart domain. -/
public theorem isCompact_inter_preimage_proj {K : Set Q} (hK : IsCompact K) (hV : K ⊆ C.V) :
    IsCompact ((C.U : Set E) ∩ C.proj ⁻¹' K) := by
  let := C.finite
  let A : MulAction H E := linearSliceAction C.ρ
  let : SMul H E := A.toSMul
  let hc : ContinuousConstSMul H E := continuousConstSMul_linearSliceAction C.ρ
  let : ContinuousSMul H E := ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
  have hk : IsCompact ((Subtype.val : C.V → Q) ⁻¹' K) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_inter_range,
      Subtype.range_coe_subtype, ofPred_mem_eq, inter_eq_self_of_subset_left hV]
    exact hK
  have hp := (isProperMap_orbitRel_mk H C.U).isCompact_preimage
    (C.e.isCompact_preimage.mpr hk)
  have he : Subtype.val '' (Quotient.mk (orbitRel H C.U) ⁻¹' (C.e ⁻¹' (Subtype.val ⁻¹' K))) =
      (C.U : Set E) ∩ C.proj ⁻¹' K := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      simp only [mem_preimage, C.e_apply] at ha
      exact ⟨a.property, ha⟩
    · rintro ⟨hz, hkz⟩
      refine ⟨⟨z, hz⟩, ?_, rfl⟩
      simp only [mem_preimage, C.e_apply]
      exact hkz
  rw [← he]
  exact hp.image continuous_subtype_val

end

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
