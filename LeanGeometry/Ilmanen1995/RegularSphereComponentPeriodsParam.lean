module

public import LeanGeometry.Ilmanen1995.RegularSphereComponentPeriodsArcs
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Actual interval parameters of the finite real chart arcs -/

@[expose] public section

namespace LeanGeometry.Ilmanen1995

open Set Function
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X]

namespace LineChartArc

/-- The embedded coordinate arc, affinely normalized to the closed unit interval. -/
def parameter (A : LineChartArc X) (t : I) : X :=
  A.chart (A.left + (A.right - A.left) * t.val)

private theorem affine_mem (A : LineChartArc X) (t : I) :
    A.left + (A.right - A.left) * t.val ∈ Icc A.left A.right := by
  have hT := t.property
  have hD : 0 < A.right - A.left := sub_pos.mpr A.lt
  exact ⟨by nlinarith [mul_nonneg hD.le hT.1],
    by nlinarith [mul_le_mul_of_nonneg_left hT.2 hD.le]⟩

theorem continuous_parameter (A : LineChartArc X) : Continuous A.parameter :=
  A.chart.continuousOn.comp_continuous
    (continuous_const.add (continuous_const.mul continuous_subtype_val))
    (fun t ↦ A.interval_source (A.affine_mem t))

theorem injective_parameter (A : LineChartArc X) : Injective A.parameter := by
  intro t s h
  have hSame := A.chart.injOn (A.interval_source (A.affine_mem t))
    (A.interval_source (A.affine_mem s)) h
  apply Subtype.ext
  exact mul_left_cancel₀ (sub_ne_zero.mpr A.lt.ne') (add_left_cancel hSame)

theorem isClosedEmbedding_parameter [T2Space X] (A : LineChartArc X) :
    Topology.IsClosedEmbedding A.parameter :=
  A.continuous_parameter.isClosedEmbedding A.injective_parameter

@[simp] theorem parameter_zero (A : LineChartArc X) :
    A.parameter 0 = A.chart A.left := by simp [parameter]

@[simp] theorem parameter_one (A : LineChartArc X) :
    A.parameter 1 = A.chart A.right := by simp [parameter]

theorem parameter_mem_openArc (A : LineChartArc X) (t : Ioo (0 : ℝ) 1) :
    A.parameter ⟨t.val, Ioo_subset_Icc_self t.property⟩ ∈ A.openArc := by
  have ht := t.property
  have hD : 0 < A.right - A.left := sub_pos.mpr A.lt
  exact ⟨_, ⟨by nlinarith [mul_pos hD ht.1],
    by nlinarith [mul_lt_mul_of_pos_left ht.2 hD]⟩, rfl⟩

theorem parameter_image_open (A : LineChartArc X) :
    (fun t : Ioo (0 : ℝ) 1 ↦ A.parameter ⟨t.val, Ioo_subset_Icc_self t.property⟩) ''
      univ = A.openArc := by
  rw [image_univ]
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact A.parameter_mem_openArc t
  · rintro _ ⟨t, ht, rfl⟩
    let v := (t - A.left) / (A.right - A.left)
    have hD : 0 < A.right - A.left := sub_pos.mpr A.lt
    have hv : v ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (sub_pos.mpr ht.1) hD,
      (div_lt_one₀ hD).mpr (sub_lt_sub_right ht.2 _)⟩
    refine ⟨⟨v, hv⟩, ?_⟩
    change A.chart (A.left + (A.right - A.left) * v) = A.chart t
    congr 1
    dsimp only [v]
    field_simp
    ring

theorem range_parameter (A : LineChartArc X) : range A.parameter = A.closedArc := by
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, A.affine_mem t, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    let v := (t - A.left) / (A.right - A.left)
    have hD : 0 < A.right - A.left := sub_pos.mpr A.lt
    have hv : v ∈ I := ⟨div_nonneg (sub_nonneg.mpr ht.1) hD.le,
      (div_le_one₀ hD).mpr (sub_le_sub_right ht.2 _)⟩
    refine ⟨⟨v, hv⟩, ?_⟩
    change A.chart (A.left + (A.right - A.left) * v) = A.chart t
    congr 1
    dsimp only [v]
    field_simp
    ring

/-- Every physical point off the marked vertices has exactly one open arc and
one normalized parameter. This is the actual connected-component labeling. -/
theorem existsUnique_openParameter {V : Set X}
    (A : ConnectedComponents ↥(Vᶜ) → LineChartArc X)
    (hOpen : ∀ e, (A e).openArc = Subtype.val '' (ConnectedComponents.mk ⁻¹' {e}))
    {x : X} (hx : x ∉ V) :
    ∃! et : ConnectedComponents ↥(Vᶜ) × Ioo (0 : ℝ) 1,
      (A et.1).parameter ⟨et.2.val, Ioo_subset_Icc_self et.2.property⟩ = x := by
  let e := ConnectedComponents.mk (⟨x, hx⟩ : ↥(Vᶜ))
  have hex : x ∈ (A e).openArc := by
    rw [hOpen]
    exact ⟨⟨x, hx⟩, rfl, rfl⟩
  rw [← (A e).parameter_image_open, image_univ] at hex
  obtain ⟨t, ht⟩ := hex
  refine ⟨⟨e, t⟩, ht, ?_⟩
  rintro ⟨f, s⟩ hs
  have hfx : x ∈ (A f).openArc := by
    rw [← (A f).parameter_image_open, image_univ]
    exact ⟨s, hs⟩
  rw [hOpen] at hfx
  obtain ⟨z, hz, hzx⟩ := hfx
  have hz' : z = ⟨x, hx⟩ := Subtype.ext hzx
  have hef : e = f := by simpa only [hz', mem_preimage, mem_singleton_iff, e] using hz
  cases hef
  have hSame : (⟨s.val, Ioo_subset_Icc_self s.property⟩ : I) =
      ⟨t.val, Ioo_subset_Icc_self t.property⟩ :=
    (A e).injective_parameter (hs.trans ht.symm)
  exact Prod.ext rfl (Subtype.ext (congrArg (fun u : I ↦ u.val) hSame))

end LineChartArc
end LeanGeometry.Ilmanen1995
