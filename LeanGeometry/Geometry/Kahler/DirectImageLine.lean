module

public import LeanGeometry.Geometry.Kahler.AnticanonicalImageMetric

/-! # The metric of an anticanonical line

A smooth positive volume is the squared norm of the dual canonical
frame. The norm of a general multivector is independent of the frame.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex IsManifold Module
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {d : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(d) Y]

/-- The squared Hermitian norm of a multivector, using the volume as
the coefficient of the metric on the anticanonical line. -/
@[expose] noncomputable def anticanonicalLineNormSq (Ω : PositiveVolume d Y) (y : Y)
    (β : Dual ℂ (CanonicalLine d Y y)) : ℝ :=
  normSq (β (canonicalFrame (chartAt V(d) y) y)) * Ω.atlasDensity (chartAt V(d) y) y

variable [IsManifold I(d) ω Y] (Ω : PositiveVolume d Y) {y : Y}
    {a : OpenPartialHomeomorph Y V(d)}

/-- Coordinate expression in any maximal holomorphic chart. -/
theorem anticanonicalLineNormSq_eq (ha : a ∈ maximalAtlas I(d) ω Y) (hy : y ∈ a.source)
    (β : Dual ℂ (CanonicalLine d Y y)) :
    anticanonicalLineNormSq Ω y β = normSq (β (canonicalFrame a y)) * Ω.atlasDensity a y := by
  let t := chartAt V(d) y
  have ht : t ∈ maximalAtlas I(d) ω Y := chart_mem_maximalAtlas _
  have hx : y ∈ t.source := mem_chart_source _ _
  have he := (canonicalCoordinates ht hx).symm_apply_apply (canonicalFrame a y)
  rw [canonicalCoordinates_symm_apply,canonicalCoordinates_apply,canonicalCoeff_frame ht ha hx hy]
    at he
  change normSq (β (canonicalFrame t y)) * Ω.atlasDensity t y = _
  rw [← he,map_smul,smul_eq_mul,map_mul,Ω.atlasDensity_change ht ha hx hy]
  ac_rfl

/-- Coordinate expression in any chart of the given atlas. -/
theorem anticanonicalLineNormSq_chart (e : Chart d Y) (hy : y ∈ e.val.source)
    (β : Dual ℂ (CanonicalLine d Y y)) :
    anticanonicalLineNormSq Ω y β =
      normSq (β (canonicalFrame e.val y)) * Ω.density e (e.val y) := by
  have he := subset_maximalAtlas (I := I(d)) (n := ω) e.property
  rw [anticanonicalLineNormSq_eq Ω he hy, Ω.atlasDensity_eq he hy e hy,
    canonicalTransition_self hy, map_one, one_mul]

/-- The volume coefficient is the squared norm of the dual frame. -/
theorem anticanonicalLineNormSq_frame (e : Chart d Y) (hy : y ∈ e.val.source) :
    anticanonicalLineNormSq Ω y (anticanonicalFrame e.val y) = Ω.density e (e.val y) := by
  have he := subset_maximalAtlas (I := I(d)) (n := ω) e.property
  rw [anticanonicalLineNormSq_chart Ω e hy]
  change normSq (canonicalCoeff e.val y (canonicalFrame e.val y)) * _ = _
  rw [canonicalCoeff_frame he he hy hy, canonicalTransition_self hy, map_one, one_mul]

/-- Positive definiteness on the dual canonical line. -/
theorem anticanonicalLineNormSq_pos {β : Dual ℂ (CanonicalLine d Y y)} (hβ : β ≠ 0) :
    0 < anticanonicalLineNormSq Ω y β := by
  let t := chartAt V(d) y
  have ht : t ∈ maximalAtlas I(d) ω Y := chart_mem_maximalAtlas _
  have hy : y ∈ t.source := mem_chart_source _ _
  have h := (anticanonicalCoordinates ht hy).injective.ne hβ
  rw [map_zero] at h
  rw [anticanonicalCoordinates_apply] at h
  exact mul_pos (normSq_pos.mpr h) (Ω.atlasDensity_pos ht hy)

end LeanGeometry.Kahler
