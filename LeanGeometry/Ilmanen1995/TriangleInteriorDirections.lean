module

public import LeanGeometry.Ilmanen1995.TriangleTangentCones
import all LeanGeometry.Ilmanen1995.TriangleTangentCones

/-! # Interior directions through an arbitrary point of a regular triangle -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

/-- Every point of a regular reference triangle, including an edge point
and a corner, has a nonempty open set of actual interior ray directions.
The witnesses can be taken in any prescribed reference neighborhood. -/
public theorem exists_open_triangleInteriorDirections {f : Plane → Plane} {z : Plane}
    {L : Plane ≃L[ℝ] Plane} (hf : HasStrictFDerivAt f (L : Plane →L[ℝ] Plane) z)
    (hz : z ∈ Δ) {W : Set Plane} (hW : W ∈ 𝓝 z) :
    ∃ V : Set Plane, IsOpen V ∧ V.Nonempty ∧
      ∀ u ∈ V, ∀ᶠ t in 𝓝[>] (0 : ℝ), f z+t • u ∈ f '' (interior Δ ∩ W) := by
  let Q : Set Plane := {u |
    (z.1 = 0 → 0 < u.1) ∧ (z.2 = 0 → 0 < u.2) ∧ (z.1+z.2 = 1 → u.1+u.2 < 0)}
  let V := L.symm ⁻¹' Q
  have hQ₁ : IsOpen {u : Plane | z.1 = 0 → 0 < u.1} := by
    by_cases h : z.1 = 0
    · simpa [h] using (isOpen_lt continuous_const (continuous_fst : Continuous (Prod.fst : Plane → ℝ))
        : IsOpen {u : Plane | 0 < u.1})
    · simp [h]
  have hQ₂ : IsOpen {u : Plane | z.2 = 0 → 0 < u.2} := by
    by_cases h : z.2 = 0
    · simpa [h] using (isOpen_lt continuous_const (continuous_snd : Continuous (Prod.snd : Plane → ℝ))
        : IsOpen {u : Plane | 0 < u.2})
    · simp [h]
  have hQ₃ : IsOpen {u : Plane | z.1+z.2 = 1 → u.1+u.2 < 0} := by
    by_cases h : z.1+z.2 = 1
    · simpa [h] using (isOpen_lt (continuous_fst.add continuous_snd) continuous_const
        : IsOpen {u : Plane | u.1 + u.2 < 0})
    · simp [h]
  have hQ : IsOpen Q := hQ₁.inter (hQ₂.inter hQ₃)
  have hQnonempty : Q.Nonempty := by
    refine ⟨(1/3-z.1,1/3-z.2),fun h ↦ by linarith,fun h ↦ by linarith,fun h ↦ by linarith⟩
  refine ⟨V,hQ.preimage L.symm.continuous,?_,?_⟩
  · obtain ⟨v,hv⟩ := hQnonempty
    exact ⟨L v,by simpa [V] using hv⟩
  intro u hu
  let G := hf.localInverse f L z
  have hRay := vertexRay_tendsto (f z) u
  have hG := hf.localInverse_tendsto.comp hRay
  have hS := (inverseVertexRay_slope hf u).eventually (hQ.mem_nhds hu)
  have hRight := hRay.eventually hf.eventually_right_inverse
  have hNear₁ : ∀ᶠ w in 𝓝 z, z.1 ≠ 0 → 0 < w.1 := by
    by_cases h : z.1 = 0
    · exact Filter.Eventually.of_forall (fun _ hn ↦ (hn h).elim)
    · have hNear : ∀ᶠ w : Plane in 𝓝 z, 0 < w.1 :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds
          (lt_of_le_of_ne hz.1.1 (fun he ↦ h he.symm))
      exact hNear.mono (fun _ hw _ ↦ hw)
  have hNear₂ : ∀ᶠ w in 𝓝 z, z.2 ≠ 0 → 0 < w.2 := by
    by_cases h : z.2 = 0
    · exact Filter.Eventually.of_forall (fun _ hn ↦ (hn h).elim)
    · have hNear : ∀ᶠ w : Plane in 𝓝 z, 0 < w.2 :=
        (isOpen_lt continuous_const continuous_snd).mem_nhds
          (lt_of_le_of_ne hz.2.1 (fun he ↦ h he.symm))
      exact hNear.mono (fun _ hw _ ↦ hw)
  have hNear₃ : ∀ᶠ w in 𝓝 z, z.1+z.2 ≠ 1 → w.1+w.2 < 1 := by
    by_cases h : z.1+z.2 = 1
    · exact Filter.Eventually.of_forall (fun _ hn ↦ (hn h).elim)
    · have hle : z.1+z.2 ≤ 1 := by linarith [hz.2.2]
      have hNear : ∀ᶠ w : Plane in 𝓝 z, w.1+w.2 < 1 :=
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const).mem_nhds (lt_of_le_of_ne hle h)
      exact hNear.mono (fun _ hw _ ↦ hw)
  filter_upwards [hS,hRight,hG.eventually hW,hG.eventually hNear₁,hG.eventually hNear₂,
    hG.eventually hNear₃,self_mem_nhdsWithin] with t htQ htR htW hn₁ hn₂ hn₃ ht
  refine ⟨G (f z+t • u),⟨openTriangle_subset_interior ?_,htW⟩,htR⟩
  let w := G (f z+t • u)
  have ht' : 0 < t := ht
  have hpos := inv_pos.mpr ht'
  have hm₁ (h : z.1 = 0) : 0 < t⁻¹ * (w.1-z.1) := htQ.1 h
  have hm₂ (h : z.2 = 0) : 0 < t⁻¹ * (w.2-z.2) := htQ.2.1 h
  have hm₃ (h : z.1+z.2 = 1) : t⁻¹*((w.1-z.1)+(w.2-z.2)) < 0 := by
    rw [mul_add]
    exact htQ.2.2 h
  change 0 < w.1 ∧ 0 < w.2 ∧ w.1+w.2 < 1
  refine ⟨?_,?_,?_⟩
  · by_cases h : z.1 = 0
    · simpa only [h,sub_zero] using (mul_pos_iff_of_pos_left hpos).mp (hm₁ h)
    · exact hn₁ h
  · by_cases h : z.2 = 0
    · simpa only [h,sub_zero] using (mul_pos_iff_of_pos_left hpos).mp (hm₂ h)
    · exact hn₂ h
  · by_cases h : z.1+z.2 = 1
    · have hh : (w.1-z.1)+(w.2-z.2) < 0 :=
        (mul_lt_mul_iff_of_pos_left hpos).mp (by simpa only [mul_zero] using hm₃ h)
      linarith
    · exact hn₃ h

end LeanGeometry.Ilmanen1995
