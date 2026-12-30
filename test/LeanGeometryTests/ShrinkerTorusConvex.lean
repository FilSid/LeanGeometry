module

import LeanGeometry.Bridges.Kahler.ShrinkerTorusConvex
import LeanGeometry.Analysis.MomentLevel
import Mathlib.Util.AssertNoSorry

/-! Local convexity including rank zero, and component levels on a proper cover. -/

open LeanGeometry LeanGeometry.Kahler KAWA Set
open scoped ContDiff Manifold Topology

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "L" => (Fin k → ℝ)

section Torus

variable {G : Type*} [TopologicalSpace G] [Group G] [MulAction G X] [ContinuousSMul G X]
    (hw : IsPositiveForm w) (e : G ≃ₜ* (Fin k → Circle))
    (hh : ∀ g : G, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun x : X ↦ g • x))
    (hp : ∀ (g : G) (q : Chart n X) z, z ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun x : X ↦ g • x) q z u v = w.val q z ![u, v])
    (μ : X → (Fin k → ℝ) →L[ℝ] ℝ)
    (hμ : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, (Fin k → ℝ) →L[ℝ] ℝ) ∞ μ)
    (hm : ∀ ξ : Fin k → ℝ, ∃ u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯, (∀ x, μ x ξ = u x) ∧
      ∀ (q : Chart n X) z, z ∈ q.val.target →
        torusGenerator e q z ξ = Complex.I • hw.chartGradient u q z)

include hh hp hμ hm in
example (p : X) (W : Set X) (hW : W ∈ 𝓝 p) :
    ∃ U ⊆ W, p ∈ U ∧ TauCeti.IsConvexChart μ U :=
  hw.exists_isConvexChart_torus e hh hp μ hμ hm p W hW

include hh hp hμ hm in
example {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    (hproper : IsProperMap μ) {π : Y → X} (hπ : IsLocalHomeomorph π) (hpc : IsProperMap π)
    (ξ : L) (t : ℝ) : IsPreconnected {y | μ (π y) ξ = t} :=
  isPreconnected_level_comp_of_isConvexChart hproper
    (hw.exists_isConvexChart_torus e hh hp μ hμ hm) hπ hpc
    (ContinuousLinearMap.apply ℝ ℝ ξ).toLinearMap t

end Torus

-- A zero-dimensional torus has no angular directions. Use its actual trivial action
-- with the zero moment map on an arbitrary Kähler manifold.
example (hw : IsPositiveForm w) (p : X) (W : Set X) (hW : W ∈ 𝓝 p) :
    ∃ U ⊆ W, p ∈ U ∧ TauCeti.IsConvexChart (fun _ : X ↦ (0 : (Fin 0 → ℝ) →L[ℝ] ℝ)) U := by
  let G := Fin 0 → Circle
  let _ : MulAction G X := {
    smul := fun _ x ↦ x
    one_smul := fun _ ↦ rfl
    mul_smul := fun _ _ _ ↦ rfl }
  let _ : ContinuousSMul G X := ⟨continuous_snd⟩
  refine hw.exists_isConvexChart_torus (ContinuousMulEquiv.refl G) (fun _ ↦ contMDiff_id)
    (fun _ q z hz u v ↦ ?_) _ contMDiff_const ?_ p W hW
  · exact (w.property.2.2 q (achart V (q.val.symm z)) z hz (mem_chart_source _ _) u v).symm
  intro ξ
  refine ⟨0, fun _ ↦ rfl, fun q z hz ↦ ?_⟩
  have h0 : hw.chartGradient 0 q z = 0 := by
    by_contra he
    apply (hw q z hz _ he).ne'
    rw [hw.chartGradient_pairing 0 q hz]
    change fderiv ℝ (fun _ : V ↦ (0 : ℝ)) z _ = 0
    rw [fderiv_const_apply]
    rfl
  rw [Subsingleton.elim ξ 0, map_zero, h0, smul_zero]

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_isConvexChart_torus
