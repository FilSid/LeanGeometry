module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Holomorphic local left inverses of immersions -/

public section
namespace LeanGeometry

open Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A holomorphic immersion admits a local left inverse defined and
holomorphic on an ambient neighborhood of the image point. -/
theorem exists_contDiffAt_leftInverse_of_injective_fderiv
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    {F : E → Y} {x : E} (hF : ContDiffAt ℂ ω F x)
    (hi : Function.Injective (fderiv ℂ F x)) :
    ∃ G : Y → E, ContDiffAt ℂ ω G (F x) ∧ ∀ᶠ z in 𝓝 x, G (F z) = z := by
  let := FiniteDimensional.completeSpace ℂ E
  obtain ⟨p, hp⟩ := (fderiv ℂ F x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let L := p.toContinuousLinearMap
  let A := ContinuousLinearEquiv.refl ℂ E
  have hL : L.comp (fderiv ℂ F x) = (A : E →L[ℂ] E) :=
    ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun hp v
  have h : ContDiffAt ℂ ω (L ∘ F) x := L.contDiff.contDiffAt.comp x hF
  have hd : HasFDerivAt (L ∘ F) (A : E →L[ℂ] E) x := by
    rw [← hL]
    exact L.hasFDerivAt.comp x (hF.differentiableAt (by simp)).hasFDerivAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let G := h.localInverse hd hn
  have hG : ContDiffAt ℂ ω G (L (F x)) := h.to_localInverse hd hn
  exact ⟨G ∘ L, hG.comp _ L.contDiff.contDiffAt, (h.hasStrictFDerivAt hd hn).eventually_left_inverse⟩

end LeanGeometry
