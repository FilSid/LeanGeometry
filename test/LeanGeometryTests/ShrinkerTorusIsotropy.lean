module

import LeanGeometry.Bridges.Kahler.ShrinkerTorusIsotropyTangent
import LeanGeometry.Bridges.Kahler.KahlerSymplecticTorus
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry LeanGeometry.Kahler Multiplicative
open scoped ContDiff Manifold Topology

variable {k : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    (e : G ≃ₜ* (Fin k → Circle)) (H : Submodule ℝ (Fin k → ℝ))

example (ξ : Multiplicative H) :
    torusSubspaceExp e H ξ = e.symm (fun i ↦ Circle.exp (ξ.toAdd.val i)) :=
  torusSubspaceExp_apply e H ξ

variable [IsTopologicalGroup G]

example : (torusIsotropy e H : Set G) =
    closure (Set.range fun ξ : H ↦ e.symm (fun i ↦ Circle.exp (ξ.val i))) :=
  rfl

example : CompactSpace (torusIsotropy e H) ∧ ConnectedSpace (torusIsotropy e H) ∧
    IsMulCommutative (torusIsotropy e H) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

example : Continuous (torusIsotropy.exp e H) ∧ DenseRange (torusIsotropy.exp e H) ∧
    ∀ ξ : H, (torusIsotropy.exp e H ξ : G) = e.symm (fun i ↦ Circle.exp (ξ.val i)) :=
  ⟨torusIsotropy.continuous_exp e H, torusIsotropy.denseRange_exp e H,
    torusIsotropy.coe_exp e H⟩

example (ξ : H) (t : Multiplicative ℝ) :
    e.symm (torusOneParameter ξ.val t) ∈ torusIsotropy e H ∧
    (torusIsotropy.ray e H ξ t : G) = e.symm (torusOneParameter ξ.val t) :=
  ⟨torusIsotropy.mem_ray e H ξ t, torusIsotropy.coe_ray e H ξ t⟩

example {Y : Type*} [TopologicalSpace Y] [T1Space Y] {F : torusIsotropy e H → Y}
    (hc : Continuous F) (y : Y) :
    (∀ g, F g = y) ↔ ∀ (ξ : H) (t : ℝ), F (torusIsotropy.ray e H ξ (ofAdd t)) = y :=
  torusIsotropy.forall_eq_iff_ray e H hc y

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℝ, V)

example (ξ : H) (t : ℝ) (x : X) :
    torusIsotropy.ray e H ξ (ofAdd t) • x = torusFlow X e ξ.val t x :=
  torusIsotropy.ray_smul e H ξ t x

example (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x)) (p : X)
    (hzero : ∀ ξ : H, torusGenerator e (achart V p) (chartAt V p p) ξ.val = 0) (v : V) :
    (∀ (ξ : H) (t : ℝ), torusFlow X e ξ.val t p = p) ∧
    (∀ g : torusIsotropy e H, g • p = p) ∧
    Continuous (fun g : torusIsotropy e H ↦ (mfderiv J J (fun x : X ↦ g • x) p v : V)) ∧
    ((∀ g : torusIsotropy e H, (mfderiv J J (fun x : X ↦ g • x) p v : V) = v) ↔
      ∀ (ξ : H) (t : ℝ), (mfderiv J J (torusFlow X e ξ.val t) p v : V) = v) := by
  have hfix := torusIsotropy.smul_eq_self e H hh (achart V p) (mem_chart_source _ _) hzero
  exact ⟨torusIsotropy.torusFlow_eq_self e H hh (achart V p) (mem_chart_source _ _) hzero,
    hfix, continuous_mfderiv_smul_of_fixed (fun g ↦ hh g.val) hfix v,
    torusIsotropy.mfderiv_eq_self_iff_ray e H hh hfix v⟩

-- From the actual kernel of the velocity obtain a Darboux chart where the
-- common fixed locus is cut out by the infinitesimal tangent action.
example {w : ↥(closedForms n X)} (hw : IsPositiveForm w)
    (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x))
    (hp : ∀ (g : G) (q : Chart n X) z, z ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun x : X ↦ g • x) q z u v = w.val q z ![u, v])
    (p : X) :
    let H := LinearMap.ker (torusGenerator e (achart V p) (chartAt V p p)).toLinearMap
    ∃ c : PartialDiffeomorph J J X V ∞, p ∈ c.source ∧ c p = 0 ∧
      ∀ x ∈ c.source, (∀ g : torusIsotropy e H, g • x = x) ↔
        ∀ ξ : H, HasDerivAt
          (fun t ↦ (mfderiv J J (torusFlow X e ξ.val t) p (c x) : V)) 0 0 := by
  intro H
  have hfix := torusIsotropy.smul_eq_self e H hh (achart V p) (mem_chart_source _ _)
    (fun ξ ↦ ξ.property)
  obtain ⟨c, hcp, hc0, -, -, he⟩ :=
    hw.exists_equivariant_darbouxChart_subgroup e (torusIsotropy e H) hh hp hfix
  exact ⟨c, hcp, hc0, fun x hx ↦ (he x hx).trans
    (torusIsotropy.mfderiv_eq_self_iff_hasDerivAt_zero e H hh hfix (c x))⟩

assert_no_sorry torusSubspaceExp
assert_no_sorry torusSubspaceExp_apply
assert_no_sorry torusIsotropy
assert_no_sorry torusIsotropy.instCompactSpace
assert_no_sorry torusIsotropy.instConnectedSpace
assert_no_sorry torusIsotropy.instIsMulCommutative
assert_no_sorry torusIsotropy.exp
assert_no_sorry torusIsotropy.coe_exp
assert_no_sorry torusIsotropy.continuous_exp
assert_no_sorry torusIsotropy.denseRange_exp
assert_no_sorry torusIsotropy.mem_ray
assert_no_sorry torusIsotropy.ray
assert_no_sorry torusIsotropy.coe_ray
assert_no_sorry torusIsotropy.ray_smul
assert_no_sorry torusIsotropy.forall_eq_iff_ray
assert_no_sorry torusIsotropy.torusFlow_eq_self
assert_no_sorry torusIsotropy.smul_eq_self
assert_no_sorry continuous_mfderiv_smul_of_fixed
assert_no_sorry torusIsotropy.mfderiv_eq_self_iff_ray
assert_no_sorry torusIsotropy.mfderiv_eq_self_iff_hasDerivAt_zero
