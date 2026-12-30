module

public import LeanGeometry.Bridges.Kahler.KahlerSymplecticAction
public import LeanGeometry.Bridges.Kahler.ShrinkerTorusSmooth
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-! # Equivariant Darboux charts for compact subgroups of a torus

Represent a compact subgroup of a product of circles in the units of a complex algebra.
The closed-subgroup theorem and the holomorphic action give a smooth action of the
original subgroup. The Darboux chart therefore uses the original action even when no Lie
group structure on the torus or the subgroup was specified.
-/

public section
namespace LeanGeometry.Kahler

open KAWA TauCeti Set
open scoped ContDiff Manifold

variable {k : ℕ} {G : Type*} [TopologicalSpace G] [Group G]

/-- A compact subgroup of a topological torus carries a finite-dimensional real Lie
structure for its given topology. The subgroup need not be connected. -/
theorem exists_lieGroup_subgroup_pi_circle (e : G ≃ₜ* (Fin k → Circle)) (H : Subgroup G)
    [CompactSpace H] :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (_ : ChartedSpace E H), LieGroup 𝓘(ℝ, E) ∞ H := by
  let A := Fin k → ℂ
  let φ : H →* A := {
    toFun := fun h i ↦ (e h.val i : ℂ)
    map_one' := by ext i; simp [A]
    map_mul' := by intro a b; ext i; simp [A] }
  have hc : Continuous φ := continuous_pi fun i ↦
    (continuous_apply i |>.comp (e.continuous.comp continuous_subtype_val)).subtype_val
  have hi : Function.Injective φ := fun _ _ he ↦
    Subtype.ext (e.injective (funext fun i ↦ Subtype.ext (congrFun he i)))
  have hc' : Continuous φ.toHomUnits :=
    Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr hc
  have hi' : Function.Injective φ.toHomUnits := fun _ _ h ↦ hi (congrArg Units.val h)
  let ψ : H →ₜ* Aˣ := ⟨φ.toHomUnits, hc'⟩
  let b := ψ.equivRangeOfIsEmbedding (hc'.isClosedEmbedding hi').isEmbedding
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, A)) (K := φ.toHomUnits.range)
    (isCompact_range hc').isClosed
  let E := (Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, A)) φ.toHomUnits.range).toSubmodule
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, A) Aˣ) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, A)) (n := ∞) (by simp) (1 : Aˣ))
  let _ := d.chartedSpace
  let _ := d.lieGroup
  exact ⟨E, inferInstance, inferInstance, inferInstance, b.toHomeomorph.pullbackChartedSpace,
    b.lieGroup_pullbackChartedSpace (I := 𝓘(ℝ, E)) (n := ∞)⟩

attribute [local instance] KAWA.real_smooth_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "IC" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℝ, V)

/-- At a fixed point of a compact subgroup of a torus of holomorphic Kähler isometries,
there is a Darboux chart in which that subgroup acts by its tangent representation. -/
theorem IsPositiveForm.exists_equivariant_darbouxChart_subgroup (hw : IsPositiveForm w)
    (e : G ≃ₜ* (Fin k → Circle)) (H : Subgroup G) [CompactSpace H]
    (hh : ∀ g : G, ContMDiff IC IC ω (fun x : X ↦ g • x))
    (hp : ∀ (g : G) (q : Chart n X) z, z ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun x : X ↦ g • x) q z u v = w.val q z ![u, v])
    {p : X} (hfix : ∀ g : H, g • p = p) :
    ∃ c : PartialDiffeomorph J J X V ∞, p ∈ c.source ∧ c p = 0 ∧
      (∀ g : H, ∀ x ∈ c.source,
        g • x ∈ c.source ∧ c (g • x) = mfderiv J J (g • ·) p (c x)) ∧
      (∀ x ∈ c.source, ∀ u v : TangentSpace J x,
        (kahlerTwoForm w).eval₂ x u v =
          (kahlerTwoForm w).eval₂ p (mvfderiv J c x u) (mvfderiv J c x v)) ∧
      ∀ x ∈ c.source,
        (∀ g : H, g • x = x) ↔ ∀ g : H, mfderiv J J (g • ·) p (c x) = c x := by
  obtain ⟨E, ne, se, fe, ce, le⟩ := exists_lieGroup_subgroup_pi_circle e H
  let _ : T2Space G := e.toHomeomorph.symm.t2Space
  let _ : IsMulCommutative G := IsMulCommutative.of_comm fun a b ↦
    e.injective (by rw [map_mul, map_mul, mul_comm])
  let _ := topologicalGroup_of_lieGroup (G := H) 𝓘(ℝ, E) ∞
  let _ := contMDiffSMul_of_holomorphic (G := H) 𝓘(ℝ, E) (fun g ↦ hh g.val)
  exact hw.exists_equivariant_darbouxChart (IG := 𝓘(ℝ, E)) (fun g ↦ hh g.val)
    (fun g ↦ hp g.val) hfix

end LeanGeometry.Kahler
