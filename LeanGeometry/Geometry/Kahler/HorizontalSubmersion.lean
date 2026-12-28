module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Projection

/-! # Horizontal geometry of a pullback form

The tangent-space argument of Xu–Zhang Lemma 3.7. The differential is
surjective and intertwines the two complex structures. Pairing the pullback
form with a rotated argument identifies the vertical kernel and makes the
restriction to the horizontal space an isometric equivalence.
-/

public section
namespace LeanGeometry.Kahler
open LinearMap
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `L` denotes the differential of the submersion. For the endomorphism
`P` associated with the pulled-back two-form, idempotence identifies its
range isometrically with the whole target. The isometry is induced by
the given differential `L`. -/
theorem horizontal_isometry_of_pullback
    (J : E ≃ₗᵢ[ℝ] E) (K : F ≃ₗᵢ[ℝ] F) {L : E →ₗ[ℝ] F} {P : Module.End ℝ E}
    (hs : Function.Surjective L) (hJ : ∀ x, L (J x) = K (L x))
    (hα : ∀ x y, ⟪K (L x), L y⟫ = ⟪J (P x), y⟫) (hp : P * P = P) :
    P.IsSymmetric ∧ (∀ x, P (J x) = J (P x)) ∧ LinearMap.ker P = LinearMap.ker L ∧
      ∃ e : LinearMap.range P ≃ₗᵢ[ℝ] F, ∀ x, e x = L x := by
  have hg (x y : E) : ⟪L x, L y⟫ = ⟪P x, y⟫ := by
    have h := hα x (J y)
    rwa [hJ, K.inner_map_map, J.inner_map_map] at h
  have hsymm : P.IsSymmetric := by
    intro x y
    rw [← real_inner_comm x (P y), ← hg, ← hg, real_inner_comm]
  have hcomm (x : E) : P (J x) = J (P x) := by
    apply ext_inner_right ℝ
    intro y
    rw [← hg, hJ, hα]
  have hker : LinearMap.ker P = LinearMap.ker L := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hx
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [hg, hx, inner_zero_left]
    · intro hx
      apply ext_inner_right ℝ
      intro y
      rw [← hg, hx, inner_zero_left, inner_zero_left]
  have hid (x : E) : P (P x) = P x := congrArg (fun M : Module.End ℝ E ↦ M x) hp
  have hi : ∀ x y : LinearMap.range P, ⟪L x, L y⟫ = ⟪x, y⟫ := by
    rintro ⟨_, v, rfl⟩ y
    rw [hg]
    exact congrArg (fun z ↦ ⟪z, (y : E)⟫) (hid v)
  let e := (L.domRestrict (LinearMap.range P)).isometryOfInner hi
  have he : Function.Surjective e := by
    intro y
    obtain ⟨x, rfl⟩ := hs y
    refine ⟨⟨P x, x, rfl⟩, ?_⟩
    change L (P x) = L x
    have hv : P x - x ∈ LinearMap.ker P := by
      rw [LinearMap.mem_ker, map_sub, hid, sub_self]
    rw [hker, LinearMap.mem_ker, map_sub, sub_eq_zero] at hv
    exact hv
  exact ⟨hsymm, hcomm, hker, LinearIsometryEquiv.ofSurjective e he, fun _ ↦ rfl⟩

end LeanGeometry.Kahler
