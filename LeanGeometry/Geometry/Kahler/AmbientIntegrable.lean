module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Compactness.Compact

/-! # From local mass over an ambient space to integrable tests

Use neighbourhoods pulled back from the ambient space, including
neighbourhoods of points outside the image.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory Filter Set
open scoped Topology

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] {μ : Measure X}

/-- Compact support in the ambient space suffices when there is
local integrability over all points in that support. -/
theorem integrable_of_ambient_support {j : X → Y} {K : Set Y} (hk : IsCompact K)
    {D : X → ℝ} (hs : ∀ x, D x ≠ 0 → j x ∈ K)
    (hi : ∀ y ∈ K, IntegrableAtFilter D (comap j (𝓝 y)) μ) :
    Integrable D μ := by
  apply (integrableOn_iff_integrable_of_support_subset
    (s := j ⁻¹' K) (fun x hx ↦ hs x hx)).mp
  refine hk.induction_on (p := fun s ↦ IntegrableOn D (j ⁻¹' s) μ) ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ h ht ↦ ht.mono_set (preimage_mono h)
  · intro s t ha hb
    rw [preimage_union]
    exact ha.union hb
  intro y hy
  obtain ⟨s,hs',his⟩ := hi y hy
  obtain ⟨U,hU,hsub⟩ := mem_comap.mp hs'
  exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,his.mono_set hsub⟩

/-- Multiply a density by a potential only known to be measurable and
bounded on the test domain. Values elsewhere do not matter. -/
theorem integrable_mul_of_support {D : X → ℝ} (hi : Integrable D μ)
    {U : Set X} (hs : ∀ x, D x ≠ 0 → x ∈ U) (hU : MeasurableSet U)
    {ψ : X → ℝ} (hm : AEStronglyMeasurable ψ (μ.restrict U))
    {B : ℝ} (hb : ∀ x ∈ U, |ψ x| ≤ B) :
    Integrable (fun x ↦ ψ x * D x) μ := by
  apply (integrableOn_iff_integrable_of_support_subset (s := U)
    (fun x hx ↦ hs x (right_ne_zero_of_mul hx))).mp
  apply (show Integrable D (μ.restrict U) from hi.integrableOn).bdd_mul (c := B) hm
  filter_upwards [ae_restrict_mem hU] with x hx
  exact (Real.norm_eq_abs _).trans_le (hb x hx)

end LeanGeometry.Kahler
