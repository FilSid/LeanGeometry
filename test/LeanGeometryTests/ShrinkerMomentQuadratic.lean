module

import LeanGeometry.Bridges.Kahler.ShrinkerMomentQuadratic
import LeanGeometry.Bridges.Kahler.KahlerMomentWeights
import Mathlib.Util.AssertNoSorry

/-! Check the infinitesimal isotropy representation, then compute all
stabilizer components as weighted squares on the same Darboux ball. -/

open LeanGeometry.Kahler KAWA TauCeti Set
open scoped ContDiff Manifold

attribute [local instance] KAWA.real_smooth_manifold

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {w : ↥(closedForms n X)}
    {G : Type*} [TopologicalSpace G] [Group G] [MulAction G X] [ContinuousSMul G X]
    (e : G ≃ₜ* (Fin k → Circle))
    (hh : ∀ g : G, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun x : X ↦ g • x))
    (p : X) (H : Submodule ℝ (Fin k → ℝ))
local notation "V" => (Fin n → ℂ)
local notation "J" => 𝓘(ℝ, V)

include hh H p in
noncomputable example : H →L[ℝ] (V →L[ℂ] V) := torusLinearization e hh p H

example (ξ : H) :
    torusLinearization e hh p H ξ =
      fderiv ℂ (fun y ↦ torusGenerator e (achart V p) y ξ.val) (chartAt V p p) :=
  torusLinearization_apply e hh p H ξ

section Tangent

variable (hfix : ∀ (ξ : H) (t : ℝ), torusFlow X e ξ.val t p = p)
include hfix

example (ξ : H) (v : V) :
    HasDerivAt (fun t ↦ (mfderiv J J (torusFlow X e ξ.val t) p v : V))
      (torusLinearization e hh p H ξ v) 0 :=
  hasDerivAt_torusLinearization e hh p H hfix ξ v

example (ξ η : H) (v : V) :
    torusLinearization e hh p H ξ (torusLinearization e hh p H η v) =
      torusLinearization e hh p H η (torusLinearization e hh p H ξ v) :=
  torusLinearization_commute e hh p H hfix ξ η v

end Tangent

variable (hzero : ∀ ξ : H,
      torusGenerator e (achart (Fin n → ℂ) p) (chartAt (Fin n → ℂ) p p) ξ.val = 0)
    (hp : ∀ (g : G) (q : Chart n X) z, z ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun x : X ↦ g • x) q z u v = w.val q z ![u, v])
include hzero

include hp in
example (ξ : H) (u v : V) :
    w.val (achart V p) (chartAt V p p) ![torusLinearization e hh p H ξ u, v] +
      w.val (achart V p) (chartAt V p p) ![u, torusLinearization e hh p H ξ v] = 0 :=
  torusLinearization_skew e hh p H hzero hp ξ u v

variable [IsTopologicalGroup G]

example (v : V) :
    (∀ ξ : H, torusLinearization e hh p H ξ v = 0) ↔
      ∀ g : torusIsotropy e H, (mfderiv J J (fun x : X ↦ g • x) p v : V) = v :=
  torusLinearization_eq_zero_iff e hh p H hzero v

variable (hw : IsPositiveForm w) (μ : X → (Fin k → ℝ) →L[ℝ] ℝ)
    (hm : ∀ ξ : Fin k → ℝ, ∃ u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯, (∀ x, μ x ξ = u x) ∧
      ∀ (q : Chart n X) z, z ∈ q.val.target →
        torusGenerator e q z ξ = Complex.I • hw.chartGradient u q z)
include hm

section Chart

variable (c : PartialDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) X (Fin n → ℂ) ∞)
    (hcp : p ∈ c.source) (hc0 : c p = 0)
    (he : ∀ g : torusIsotropy e H, ∀ x ∈ c.source,
      g • x ∈ c.source ∧ c (g • x) = mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (g • ·) p (c x))
    (hω : ∀ x ∈ c.source, ∀ a b : TangentSpace 𝓘(ℝ, Fin n → ℂ) x,
      (kahlerTwoForm w).eval₂ x a b = (kahlerTwoForm w).eval₂ p
        (mvfderiv 𝓘(ℝ, Fin n → ℂ) c x a) (mvfderiv 𝓘(ℝ, Fin n → ℂ) c x b))
include he hcp hc0 hω

example (v : V) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ c.target) (ξ : H) :
    μ (c.symm v) ξ.val = μ p ξ.val -
      w.val (achart V p) (chartAt V p p) ![torusLinearization e hh p H ξ v, v] / 2 :=
  hw.moment_quadratic_of_equivariant_chart e hh p H hzero μ hm c hcp hc0 he hω v hseg ξ

example :
    ∃ r > 0, Metric.ball (0 : V) r ⊆ c.target ∧ ∀ v ∈ Metric.ball (0 : V) r, ∀ ξ : H,
      μ (c.symm v) ξ.val = μ p ξ.val -
        w.val (achart V p) (chartAt V p p) ![torusLinearization e hh p H ξ v, v] / 2 :=
  hw.moment_quadratic_of_equivariant_chart_ball e hh p H hzero μ hm c hcp hc0 he hω

end Chart

-- Use the actual compact subgroup and a chart delivered by equivariant Darboux.
include hp hh in
example :
    ∃ (c : PartialDiffeomorph J J X V ∞) (a d : ℕ)
      (T : V ≃L[ℝ] ((Fin a → ℂ) × (Fin d → ℂ))) (α : Fin d → H →L[ℝ] ℝ),
    ∃ r > 0, p ∈ c.source ∧ c p = 0 ∧ Metric.ball (0 : V) r ⊆ c.target ∧
      (∀ v ∈ Metric.ball (0 : V) r, ∀ ξ : H,
        μ (c.symm v) ξ.val = μ p ξ.val + ∑ i, ‖(T v).2 i‖ ^ 2 * α i ξ) ∧
      ∀ x ∈ c.source, (T (c x)).2 = 0 ↔ ∀ g : torusIsotropy e H, g • x = x := by
  have hfix := torusIsotropy.smul_eq_self e H hh (achart V p) (mem_chart_source _ p) hzero
  have hf := torusIsotropy.torusFlow_eq_self e H hh (achart V p) (mem_chart_source _ p) hzero
  obtain ⟨c, hcp, hc0, he, hω, hstab⟩ :=
    hw.exists_equivariant_darbouxChart_subgroup e (torusIsotropy e H) hh hp hfix
  obtain ⟨r, hr, hsub, hQ⟩ :=
    hw.moment_quadratic_of_equivariant_chart_ball e hh p H hzero μ hm c hcp hc0 he hω
  obtain ⟨a, d, T, α, hW, hker⟩ := hw.exists_moment_weights (achart V p)
    ((achart V p).val.map_source (mem_chart_source _ p)) (torusLinearization e hh p H)
    (torusLinearization_commute e hh p H hf) (torusLinearization_skew e hh p H hzero hp)
  refine ⟨c, a, d, T, α, r, hr, hcp, hc0, hsub, ?_, ?_⟩
  · intro v hv ξ
    rw [hQ v hv ξ, ← hW, neg_div, sub_eq_add_neg]
    rfl
  intro x hx
  exact (hker _).trans ((torusLinearization_eq_zero_iff e hh p H hzero _).trans
    (hstab x hx).symm)

assert_no_sorry LeanGeometry.Kahler.torusLinearization
assert_no_sorry LeanGeometry.Kahler.torusLinearization_apply
assert_no_sorry LeanGeometry.Kahler.hasDerivAt_torusLinearization
assert_no_sorry LeanGeometry.Kahler.torusLinearization_commute
assert_no_sorry LeanGeometry.Kahler.torusLinearization_skew
assert_no_sorry LeanGeometry.Kahler.torusLinearization_eq_zero_iff
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.moment_quadratic_of_equivariant_chart
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.moment_quadratic_of_equivariant_chart_ball
