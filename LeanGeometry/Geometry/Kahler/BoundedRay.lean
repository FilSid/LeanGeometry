module

public import LeanGeometry.Geometry.Kahler.VolumeRigidity
import LeanGeometry.Geometry.Kahler.ComponentTrace

/-! # Rigidity of a Kähler ray with bounded top power -/

public section
namespace KAWA
open scoped Manifold ContDiff ENNReal
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ a : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}

/-- Rigidity of any Kähler ray with bounded volume. -/
theorem class_zero_of_bounded_kahler_ray (h₀ : IsKahler w₀)
    (hk : ∀ t : ℝ, 0 ≤ t → classOf n X (w₀ + t • a) ∈ kahlerCone n X)
    {C : ℝ} (hC : ∀ t : ℝ, 0 ≤ t → topPowerIntegral h₀ (w₀ + t • a) ≤ C) :
    classOf n X a = 0 := by
  obtain ⟨u, hu⟩ := exists_componentwise_constant_trace h₀ a
  let b := a - ddC n X u
  have hb : classOf n X b = classOf n X a := by
    exact ((class_eq_iff n X a b).mpr ⟨u, (sub_add_cancel a (ddC n X u)).symm⟩).symm
  have he (t : ℝ) : classOf n X (w₀ + t • b) = classOf n X (w₀ + t • a) := by
    rw [map_add, map_add, map_smul, map_smul, hb]
  have hz : b = 0 := by
    refine zero_of_bounded_kahler_ray_constant_trace h₀ ?_ (C := C) ?_ hu
    · intro t ht
      rw [he]
      exact hk t ht
    · intro t ht
      rw [topPowerIntegral_eq_of_class_eq h₀ (he t)]
      exact hC t ht
  rw [← hb, hz, map_zero]

end KAWA
