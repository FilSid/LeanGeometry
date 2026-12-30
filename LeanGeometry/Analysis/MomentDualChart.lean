module

public import LeanGeometry.Analysis.MomentSubmersionChart
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import LeanGeometry.Analysis.MomentConvexChartTransport
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Local convexity of a dual-valued moment map

Split off the directions in the Lie algebra whose moments are quadratic.
On a complement the annihilator condition makes the regular differential
surjective. The submersion chart then keeps the transverse variables fixed.
-/

public section
namespace LeanGeometry

open Filter Set Topology
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

private theorem exists_dual_split {K H : Submodule ℝ L} (hc : IsCompl K H) :
    ∃ T : (L →L[ℝ] ℝ) ≃L[ℝ] ((K →L[ℝ] ℝ) × (H →L[ℝ] ℝ)),
      (∀ f (ξ : K), (T f).1 ξ = f ξ) ∧ ∀ f (ξ : H), (T f).2 ξ = f ξ := by
  let A : (L →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ L := LinearMap.toContinuousLinearMap.symm
  let B := (K.prodEquivOfIsCompl H hc).dualMap
  let C := (Module.dualProdDualEquivDual ℝ K H).symm
  let D : (Module.Dual ℝ K × Module.Dual ℝ H) ≃ₗ[ℝ] ((K →L[ℝ] ℝ) × (H →L[ℝ] ℝ)) :=
    LinearMap.toContinuousLinearMap.prodCongr LinearMap.toContinuousLinearMap
  refine ⟨(A.trans (B.trans (C.trans D))).toContinuousLinearEquiv, ?_, ?_⟩
  · intro f ξ
    change f (ξ.val + (0 : L)) = _
    rw [add_zero]
  · intro f ξ
    change f ((0 : L) + ξ.val) = _
    rw [zero_add]

private theorem surjective_of_separating {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : F →L[ℝ] L →L[ℝ] ℝ) (h : ∀ ξ : L, (∀ y, A y ξ = 0) → ξ = 0) :
    Function.Surjective A := by
  let T : (L →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ L := LinearMap.toContinuousLinearMap.symm
  let B := T.toLinearMap.comp A.toLinearMap
  have hi : Function.Injective B.flip := by
    apply (injective_iff_map_eq_zero B.flip).mpr
    intro ξ hξ
    exact h ξ fun y ↦ DFunLike.congr_fun hξ y
  have hs : Function.Surjective B := LinearMap.flip_injective_iff₂.mp hi
  intro f
  obtain ⟨y,hy⟩ := hs (T f)
  exact ⟨y, T.injective hy⟩

private theorem exists_chart_of_affine_model {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] {k d : ℕ}
    (a : (A × B) ≃ᴬ[ℝ] C) (α : Fin d → B) (ν : (Fin k → ℂ) × (Fin d → ℂ) → A × B)
    (D : (Fin k → ℂ) × (Fin d → ℂ) →L[ℝ] A)
    (hg : HasStrictFDerivAt (Prod.fst ∘ ν) D 0)
    (hsurj : Function.Surjective fun y : Fin k → ℂ ↦ D (y,0))
    (hν : ν =ᶠ[𝓝 0] fun p ↦ ((Prod.fst ∘ ν) p, ∑ i, ‖p.2 i‖ ^ 2 • α i))
    (V : Set ((Fin k → ℂ) × (Fin d → ℂ))) (hV : V ∈ 𝓝 0) :
    ∃ U ⊆ V, 0 ∈ U ∧ TauCeti.IsConvexChart (a ∘ ν) U := by
  obtain ⟨U,hU,h₀,hc⟩ := exists_isConvexChart_momentSubmersion α ν hg hsurj hν hV
  exact ⟨U,hU,h₀,isConvexChart_continuousAffineEquiv_comp hc a⟩

/-- A dual-valued moment map has arbitrarily small convexity charts if
its components on a subspace are weighted squared moduli up to constants
and every direction annihilating the regular differential belongs to
that subspace. The quadratic identity need only hold near the center. -/
theorem exists_isConvexChart_momentDual {X : Type*} [TopologicalSpace X] {k d : ℕ}
    (H : Submodule ℝ L) (μ : X → L →L[ℝ] ℝ) (x : X)
    (e : OpenPartialHomeomorph X ((Fin k → ℂ) × (Fin d → ℂ)))
    (hx : x ∈ e.source) (he : e x = 0) (hμ : ContDiffAt ℝ ∞ (μ ∘ e.symm) 0)
    (α : Fin d → H →L[ℝ] ℝ)
    (hq : ∀ᶠ p in 𝓝 0, ∀ ξ : H, μ (e.symm p) ξ.val - μ x ξ.val = ∑ i, ‖p.2 i‖ ^ 2 * α i ξ)
    (hs : ∀ ξ : L, (∀ y : Fin k → ℂ, fderiv ℝ (μ ∘ e.symm) 0 (y,0) ξ = 0) → ξ ∈ H)
    (W : Set X) (hW : W ∈ 𝓝 x) :
    ∃ U ⊆ W, x ∈ U ∧ TauCeti.IsConvexChart μ U := by
  obtain ⟨K,hK⟩ := H.exists_isCompl
  obtain ⟨T,h₁,h₂⟩ := exists_dual_split hK.symm
  let ν := fun p ↦ T (μ (e.symm p) - μ x)
  let P := (ContinuousLinearMap.fst ℝ (K →L[ℝ] ℝ) (H →L[ℝ] ℝ)).comp T.toContinuousLinearMap
  let D := P.comp (fderiv ℝ (μ ∘ e.symm) 0)
  have hg : HasStrictFDerivAt (Prod.fst ∘ ν) D 0 :=
    P.hasStrictFDerivAt.comp 0 ((hμ.hasStrictFDerivAt_fderiv (by simp)).sub_const (μ x))
  have hsurj : Function.Surjective fun y : Fin k → ℂ ↦ D (y,0) := by
    apply surjective_of_separating (D.comp (ContinuousLinearMap.inl ℝ (Fin k → ℂ) (Fin d → ℂ)))
    intro ξ hξ
    apply Subtype.ext
    apply Submodule.disjoint_def.mp hK.disjoint _ _ ξ.property
    apply hs
    intro y
    rw [← h₁ _ ξ]
    exact hξ y
  have hν : ν =ᶠ[𝓝 0] fun p ↦ ((Prod.fst ∘ ν) p, ∑ i, ‖p.2 i‖ ^ 2 • α i) := by
    filter_upwards [hq] with p hp
    refine Prod.ext rfl (ContinuousLinearMap.ext fun ξ ↦ ?_)
    simp only [ν, h₂, sub_apply, sum_apply, smul_apply, smul_eq_mul, hp]
  let a := T.symm.toContinuousAffineEquiv.trans (ContinuousAffineEquiv.vaddConst ℝ (μ x))
  refine exists_isConvexChart_of_openPartialHomeomorph (g := a ∘ ν) e hx ?_ ?_ W hW
  · filter_upwards [e.open_source.mem_nhds hx] with y hy
    change μ y = T.symm (T (μ (e.symm (e y)) - μ x)) + μ x
    rw [e.left_inv hy, T.symm_apply_apply, sub_add_cancel]
  rw [he]
  exact exists_chart_of_affine_model a α ν D hg hsurj hν

end LeanGeometry
