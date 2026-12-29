module

public import LeanGeometry.Geometry.Kahler.GlobalPotential

/-!
# Spatial regularity from a coordinate cover in KAWA §3

Transfer two real derivatives through a holomorphic coordinate change.
Only the chosen point needs to belong to the covering set.
-/

public section

namespace KAWA

open Set Filter
open scoped Topology Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {s : Finset X} {e : X → Chart n X} {U : X → Set (Fin n → ℂ)}

/-- Real spatial regularity on the covering pieces gives regularity at
every point in every chart of the complex atlas. -/
theorem contDiffAt_of_cover (u : X → ℝ)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ U i)
    (h : ∀ i ∈ s, ∀ z ∈ U i, ContDiffAt ℝ 2 (u ∘ (e i).val.symm) z) :
    ∀ c : Chart n X, ∀ z ∈ c.val.target, ContDiffAt ℝ 2 (u ∘ c.val.symm) z := by
  intro c z hz
  obtain ⟨i, hi, hx, hy⟩ := hc (c.val.symm z)
  have htr := ((chart_change_contDiffAt c (e i) hz hx).of_le (m := 2) (by simp)).restrict_scalars ℝ
  refine ((h i hi _ hy).comp z htr).congr_of_eventuallyEq ?_
  filter_upwards [(c.val.continuousAt_symm hz).tendsto.eventually
    ((e i).val.open_source.eventually_mem hx)] with y hy'
  simp only [Function.comp_apply, (e i).val.left_inv hy']

end KAWA
