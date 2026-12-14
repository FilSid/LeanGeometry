module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Recovering material path regularity from an immersed image -/

namespace LeanGeometry.Ilmanen1995

open Filter Function
open scoped ContDiff Topology

/-- Locally project an immersion onto its tangent plane and invert the
result. A continuous material path whose immersed image is smooth has the
same smoothness in material coordinates at that point. -/
public theorem contDiffAt_path_of_immersed_image
    {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {n : WithTop ℕ∞} (hn : n ≠ 0) {F : X → E} {ψ : ℝ → X} {γ : ℝ → E} {s : ℝ}
    (hF : ContDiffAt ℝ n F (ψ s)) (hImm : Injective (fderiv ℝ F (ψ s)))
    (hψ : ContinuousAt ψ s) (hγ : ContDiffAt ℝ n γ s)
    (hEq : F ∘ ψ =ᶠ[𝓝 s] γ) :
    ContDiffAt ℝ n ψ s := by
  let x := ψ s
  let D := fderiv ℝ F x
  let T := LinearMap.range D.toLinearMap
  let A : X ≃ₗ[ℝ] T := LinearEquiv.ofInjective D.toLinearMap hImm
  let L : E →L[ℝ] X := A.symm.toLinearMap.toContinuousLinearMap.comp T.orthogonalProjectionOnto
  have hLeft (z : X) : L (D z) = z := by
    change A.symm (T.orthogonalProjectionOnto (D z)) = z
    have hz : T.orthogonalProjectionOnto (D z) = A z :=
      T.orthogonalProjectionOnto_mem_subspace_eq_self (A z)
    rw [hz, A.symm_apply_apply]
  let G : X → X := L ∘ F
  have hG : ContDiffAt ℝ n G x := L.contDiff.contDiffAt.comp x hF
  have hG' : HasFDerivAt G (ContinuousLinearEquiv.refl ℝ X).toContinuousLinearMap x := by
    have hD := (hF.differentiableAt hn).hasFDerivAt
    have hComp := L.hasFDerivAt.comp x hD
    have hLin : L.comp D = (ContinuousLinearEquiv.refl ℝ X).toContinuousLinearMap := by
      ext z
      exact hLeft z
    exact hLin ▸ hComp
  let B := hG.toOpenPartialHomeomorph G hG' hn
  have hx : x ∈ B.source := hG.mem_toOpenPartialHomeomorph_source hG' hn
  have hB : (B : X → X) = G := hG.toOpenPartialHomeomorph_coe hG' hn
  have hSmooth : ContDiffAt ℝ n B.symm (G x) := hG.to_localInverse hG' hn
  have hγ' : ContDiffAt ℝ n (L ∘ γ) s := L.contDiff.contDiffAt.comp s hγ
  have hValue : (L ∘ γ) s = G x := congrArg L hEq.self_of_nhds.symm
  have hComp : ContDiffAt ℝ n (B.symm ∘ L ∘ γ) s := (hValue.symm ▸ hSmooth).comp s hγ'
  apply hComp.congr_of_eventuallyEq
  filter_upwards [hEq, hψ.eventually (B.open_source.mem_nhds hx)] with t ht hSource
  change ψ t = B.symm (L (γ t))
  rw [← ht]
  change ψ t = B.symm (G (ψ t))
  rw [← congrFun hB (ψ t)]
  exact (B.left_inv hSource).symm

end LeanGeometry.Ilmanen1995
