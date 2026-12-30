module

public import LeanGeometry.Bridges.Kahler.ShrinkerMomentGeneratorFlow
public import LeanGeometry.Bridges.Kahler.ShrinkerTorusSmooth
import LeanGeometry.Bridges.Kahler.ShrinkerMoment
import Mathlib.Geometry.Manifold.Algebra.Monoid
import LeanGeometry.Bridges.Kahler.ShrinkerScalarDrift

/-! # The normalized moment map of the torus

The time-zero velocities are real linear in the direction. Normalization
by the soliton operator removes the additive constants, so the Hamiltonians
depend linearly on the direction as well. The resulting dual-valued map is
smooth, with no curvature sign or choice of normalization of the potential.
-/

public section
namespace LeanGeometry.Kahler

open KAWA IsManifold Multiplicative
open scoped Manifold ContDiff Topology

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "L" => (Fin k → ℝ)
local notation "M" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℝ, V)
local notation "FunR" => C^∞⟮J, X; ℝ⟯

namespace IsPositiveForm

theorem chartGradient_add (hw : IsPositiveForm w) (u v : FunR) (q : Chart n X) (z : V) :
    hw.chartGradient (u + v) q z = hw.chartGradient u q z + hw.chartGradient v q z := by
  simp only [chartGradient, map_add, Submodule.coe_add, Pi.add_apply, smul_add]

theorem chartGradient_smul (hw : IsPositiveForm w) (c : ℝ) (u : FunR) (q : Chart n X) (z : V) :
    hw.chartGradient (c • u) q z = c • hw.chartGradient u q z := by
  simp only [chartGradient, map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply]
  rw [smul_comm]

theorem momentOperator_add (hw : IsPositiveForm w) (f : FunR) (a : ℝ) (u v : FunR) (x : X) :
    hw.momentOperator f a (u + v) x = hw.momentOperator f a u x + hw.momentOperator f a v x := by
  have hd : hw.driftLaplacian f (u + v) x = hw.driftLaplacian f u x + hw.driftLaplacian f v x := by
    rw [show u + v = u - (-1 : ℝ) • v by simp, hw.driftLaplacian_sub, hw.driftLaplacian_smul]
    ring
  have h := hw.two_mul_momentOperator f a (u + v) x
  rw [hd, show (u + v) x = u x + v x from rfl] at h
  linarith only [h, hw.two_mul_momentOperator f a u x, hw.two_mul_momentOperator f a v x]

theorem momentOperator_smul (hw : IsPositiveForm w) (f : FunR) (a c : ℝ) (u : FunR) (x : X) :
    hw.momentOperator f a (c • u) x = c * hw.momentOperator f a u x := by
  have h := hw.two_mul_momentOperator f a (c • u) x
  rw [hw.driftLaplacian_smul, show (c • u) x = c * u x from rfl] at h
  linarith only [h, congrArg (c * ·) (hw.two_mul_momentOperator f a u x)]

end IsPositiveForm

variable [T3Space X] {G : Type*} [TopologicalSpace G] [Group G] [MulAction G X]
    [ContinuousSMul G X]

theorem IsKahlerRicciShrinker.existsUnique_torus_moment (hs : IsKahlerRicciShrinker w f a)
    (e : G ≃ₜ* (Fin k → Circle)) (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x))
    (hf : ∀ (g : G) (x : X), f (g • x) = f x)
    (hp : ∀ (g : G) (q : Chart n X) z, z ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun x : X ↦ g • x) q z u v = w.val q z ![u,v])
    (ξ : L) :
    ∃! u : FunR, (∀ (q : Chart n X) z, z ∈ q.val.target →
      torusGenerator e q z ξ = Complex.I • hs.positive.chartGradient u q z) ∧
      ∀ x, hs.positive.momentOperator f a u x = 0 := by
  have h := hs.existsUnique_moment_of_flow_zero (torusFlow X e ξ)
    (fun t ↦ hh (e.symm (torusOneParameter ξ (ofAdd t))))
    (fun t ↦ hf (e.symm (torusOneParameter ξ (ofAdd t))))
    (fun t ↦ hp (e.symm (torusOneParameter ξ (ofAdd t))))
  refine (existsUnique_congr ?_).mp h
  intro u
  apply and_congr_left'
  refine forall_congr' fun q ↦ forall_congr' fun z ↦ forall_congr' fun hz ↦ ?_
  have hd := hasDerivAt_torus_smul e hh q (q.val.map_target hz) ξ
  exact ⟨fun hu ↦ hd.unique hu, fun hu ↦ by rw [← hu]; exact hd⟩

/-- A common smooth dual-valued moment map with the normalized Hamiltonian
in every direction. -/
theorem IsKahlerRicciShrinker.exists_torus_momentMap (hs : IsKahlerRicciShrinker w f a)
    (e : G ≃ₜ* (Fin k → Circle)) (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x))
    (hf : ∀ (g : G) (x : X), f (g • x) = f x)
    (hp : ∀ (g : G) (q : Chart n X) z, z ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun x : X ↦ g • x) q z u v = w.val q z ![u,v]) :
    ∃ μ : X → L →L[ℝ] ℝ, ContMDiff J 𝓘(ℝ, L →L[ℝ] ℝ) ∞ μ ∧
      ∀ ξ : L, ∃ u : FunR, (∀ x, μ x ξ = u x) ∧
        (∀ (q : Chart n X) z, z ∈ q.val.target →
          torusGenerator e q z ξ = Complex.I • hs.positive.chartGradient u q z) ∧
        ∀ x, hs.positive.momentOperator f a u x = 0 := by
  choose U hU using fun ξ ↦ (hs.existsUnique_torus_moment e hh hf hp ξ).exists
  let F : L →ₗ[ℝ] FunR := {
    toFun := U
    map_add' := by
      intro ξ η
      refine (hs.existsUnique_torus_moment e hh hf hp (ξ + η)).unique (hU _) ⟨?_, ?_⟩
      · intro q z hz
        rw [map_add, (hU ξ).1 q z hz, (hU η).1 q z hz, hs.positive.chartGradient_add, smul_add]
      · intro x
        rw [hs.positive.momentOperator_add, (hU ξ).2, (hU η).2, add_zero]
    map_smul' := by
      intro c ξ
      change U (c • ξ) = c • U ξ
      refine (hs.existsUnique_torus_moment e hh hf hp (c • ξ)).unique (hU _) ⟨?_, ?_⟩
      · intro q z hz
        rw [map_smul, (hU ξ).1 q z hz, hs.positive.chartGradient_smul, smul_comm]
      · intro x
        rw [hs.positive.momentOperator_smul, (hU ξ).2, mul_zero] }
  let B := Pi.basisFun ℝ (Fin k)
  let μ : X → L →L[ℝ] ℝ := fun x ↦ ∑ i, F (B i) x • ContinuousLinearMap.proj i
  refine ⟨μ, ?_, fun ξ ↦ ⟨U ξ, ?_, hU ξ⟩⟩
  · exact contMDiff_finsetSum (f := fun i x ↦ F (B i) x •
      (ContinuousLinearMap.proj i : L →L[ℝ] ℝ)) fun i _ ↦ (F (B i)).contMDiff.smul contMDiff_const
  · intro x
    have h : ∑ i, ξ i • F (B i) = F ξ := by
      simpa only [map_sum, map_smul, B, Pi.basisFun_repr] using congrArg F (B.sum_repr ξ)
    let ev : FunR →ₗ[ℝ] ℝ := {
      toFun := fun u ↦ u x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    have hv := congrArg ev h
    simp only [map_sum, map_smul, smul_eq_mul] at hv
    simp only [μ, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
    exact hv

end LeanGeometry.Kahler
