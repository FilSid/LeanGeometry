module

public import LeanGeometry.Analysis.MomentDualChart
public import LeanGeometry.Bridges.Kahler.ShrinkerMomentQuadratic
import LeanGeometry.Bridges.Kahler.KahlerMomentWeights
import LeanGeometry.Bridges.Kahler.ShrinkerTorusRegular
import Mathlib.Topology.Algebra.Module.TransferInstance

/-! # Local convexity of a Hamiltonian Kähler torus action

Take the kernel of the angular velocity map at a point. The closure of its
exponential image fixes that point. An equivariant Darboux chart and simultaneous
weight coordinates split off the common fixed space. The moment components along
the kernel are exactly weighted squared moduli, while the other components have
full rank on the common fixed space.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set
open scoped ContDiff Manifold Topology

attribute [local instance] KAWA.real_smooth_manifold

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
    {G : Type*} [TopologicalSpace G] [Group G] [MulAction G X] [ContinuousSMul G X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "L" => (Fin k → ℝ)
local notation "M" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℝ, V)

/-- A Hamiltonian torus action by holomorphic Kähler isometries admits arbitrarily
small convexity charts for its dual-valued moment map at every point. -/
theorem IsPositiveForm.exists_isConvexChart_torus (hw : IsPositiveForm w)
    (e : G ≃ₜ* (Fin k → Circle)) (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x))
    (hp : ∀ (g : G) (q : Chart n X) z, z ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun x : X ↦ g • x) q z u v = w.val q z ![u, v])
    (μ : X → L →L[ℝ] ℝ) (hμ : ContMDiff J 𝓘(ℝ, L →L[ℝ] ℝ) ∞ μ)
    (hm : ∀ ξ : L, ∃ u : C^∞⟮J, X; ℝ⟯, (∀ x, μ x ξ = u x) ∧
      ∀ (q : Chart n X) z, z ∈ q.val.target →
        torusGenerator e q z ξ = Complex.I • hw.chartGradient u q z)
    (p : X) (W : Set X) (hW : W ∈ 𝓝 p) :
    ∃ U ⊆ W, p ∈ U ∧ TauCeti.IsConvexChart μ U := by
  let _ := e.isTopologicalGroup
  let q := achart V p
  have hqp : p ∈ q.val.source := mem_chart_source _ _
  let H := (torusGenerator e q (q.val p)).ker
  have hzero : ∀ ξ : H, torusGenerator e q (q.val p) ξ.val = 0 := fun ξ ↦ ξ.property
  have hfix := torusIsotropy.smul_eq_self e H hh q hqp hzero
  obtain ⟨c, hc, hc0, he, hω, _⟩ :=
    hw.exists_equivariant_darbouxChart_subgroup e (torusIsotropy e H) hh hp hfix
  have hray := torusIsotropy.torusFlow_eq_self e H hh q hqp hzero
  obtain ⟨a, d, T, α, hα, hT⟩ := hw.exists_moment_weights (achart V p)
    (z := chartAt V p p) (q.val.map_source hqp)
    (torusLinearization e hh p H) (torusLinearization_commute e hh p H hray)
    (torusLinearization_skew e hh p H hzero hp)
  obtain ⟨r, hr, _, hquad⟩ :=
    hw.moment_quadratic_of_equivariant_chart_ball e hh p H hzero μ hm c hc hc0 he hω
  obtain ⟨hd, hs⟩ := hw.torus_moment_regular e hh μ hμ hm p H (fun _ ↦ Iff.rfl)
    c hc hc0 he T hT
  let b := c.toOpenPartialHomeomorph.trans T.toHomeomorph.toOpenPartialHomeomorph
  have hb : p ∈ b.source := ⟨hc, mem_univ _⟩
  have hb0 : b p = 0 := by
    change T (c p) = 0
    rw [hc0, map_zero]
  refine exists_isConvexChart_momentDual H μ p b hb hb0 hd α ?_ hs W hW
  have ht : Tendsto T.symm (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using T.symm.continuous.tendsto 0
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ hr)] with y hy ξ
  change μ (c.symm (T.symm y)) ξ.val - μ p ξ.val = _
  rw [hquad _ hy ξ, sub_right_comm, sub_self, zero_sub, ← neg_div]
  simpa only [T.apply_symm_apply] using hα (T.symm y) ξ

end LeanGeometry.Kahler
