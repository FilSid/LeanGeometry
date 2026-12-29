module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Product
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-! # Lifting an action with a fixed point

In the setting of Sun–Zhang, Proposition 3.10, the circle action lifts
to the universal cover because it has a fixed point. Here the lifting
criterion applies to any connected and locally path connected group and
covering space. The separate stabilizer argument is in `OrbitCovering`.
-/

public section

namespace LeanGeometry

variable {G E X : Type*} [TopologicalSpace G] [TopologicalSpace E] [TopologicalSpace X]
  {p : E → X}

open Path.Homotopic in
private theorem range_le_of_constant_slice (hp : Continuous p) (f : C(G × E, X))
    (a : G) (y : E) (hf : ∀ z, p z = f (a, z)) (hconst : ∀ g, f (g, y) = f (a, y)) :
    (FundamentalGroup.map f (a, y)).range ≤
      (FundamentalGroup.mapOfEq (⟨p, hp⟩ : C(E, X)) (hf y)).range := by
  have he : p = fun z ↦ f (a, z) := funext hf
  subst p
  rw [FundamentalGroup.mapOfEq_rfl]
  rintro _ ⟨γ, rfl⟩
  refine ⟨FundamentalGroup.fromPath (projRight γ.asHom), CategoryTheory.End.ext ?_⟩
  rw [FundamentalGroup.map_apply_asHom, FundamentalGroup.map_apply_asHom]
  change (projRight γ.asHom).map ⟨fun z ↦ f (a, z), hp⟩ = γ.asHom.map f
  generalize γ.asHom = c
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  let α : Path a a := δ.map continuous_fst
  let β : Path y y := δ.map continuous_snd
  have hpath : (α.prod (Path.refl y)).trans ((Path.refl a).prod β) |>.Homotopic δ := by
    rw [Path.trans_prod_eq_prod_trans]
    exact ⟨prodHomotopy (.transRefl α) (.reflTrans β)⟩
  have hα : (α.prod (Path.refl y)).map f.continuous = Path.refl (f (a, y)) :=
    Path.ext (funext fun t ↦ hconst (α t))
  change Path.Homotopic.Quotient.mk (β.map hp) = Path.Homotopic.Quotient.mk (δ.map f.continuous)
  apply Path.Homotopic.Quotient.eq.mpr
  refine Path.Homotopic.trans ?_ (hpath.map f)
  rw [Path.map_trans, hα]
  exact (Path.Homotopic.refl_trans _).symm

variable [Group G] [MulAction G X] [ContinuousSMul G X]

/-- A connected group action with a fixed point lifts to every
path-connected cover with a point over that fixed point, assuming
local path connectedness of both the group and the total space. -/
theorem exists_continuousSMul_lift_of_fixedPoint [PathConnectedSpace G]
    [LocallyPathConnectedSpace G] [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) (y : E) (hfix : ∀ g : G, g • p y = p y) :
    ∃ _ : MulAction G E, ContinuousSMul G E ∧ ∀ (g : G) z, p (g • z) = g • p z := by
  let f : C(G × E, X) :=
    ⟨fun v ↦ v.1 • p v.2, continuous_fst.smul (hp.continuous.comp continuous_snd)⟩
  have hf (z : E) : p z = f (1, z) := (one_smul G _).symm
  obtain ⟨F, ⟨hy, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts_of_range_le (hf y)
    (range_le_of_constant_slice hp.continuous f 1 y hf fun g ↦ (hfix g).trans (hf y))
  have hl (g : G) (z : E) : p (F (g, z)) = g • p z := congrFun hF (g, z)
  have hpt (g : G) : F (g, y) = y := by
    refine (hp.const_of_comp (F.continuous.comp (continuous_id.prodMk continuous_const))
      (fun a b ↦ ?_) g 1).trans hy
    exact ((hl a y).trans (hfix a)).trans ((hl b y).trans (hfix b)).symm
  have ho : (fun z ↦ F (1, z)) = id := hp.eq_of_comp_eq
    (F.continuous.comp (continuous_const.prodMk continuous_id)) continuous_id
    (funext fun z ↦ (hl 1 z).trans (one_smul G _)) y hy
  have hm (g h : G) : (fun z ↦ F (g * h, z)) = (fun z ↦ F (g, F (h, z))) := by
    apply hp.eq_of_comp_eq (by fun_prop) (by fun_prop) _ y
    · simp only [hpt]
    · funext z
      change p (F (g * h, z)) = p (F (g, F (h, z)))
      rw [hl, hl, hl, mul_smul]
  let : MulAction G E := {
    smul g z := F (g, z)
    one_smul := congrFun ho
    mul_smul g h := congrFun (hm g h) }
  exact ⟨inferInstance, ⟨F.continuous⟩, hl⟩

end LeanGeometry
