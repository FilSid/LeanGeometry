module

import LeanGeometry.Geometry.Kahler.DirectFamilyChart
import Mathlib.Util.AssertNoSorry

/-! # Fixed-fiber chart and holomorphic density formula -/

open KAWA LeanGeometry.Kahler IsManifold
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n d r : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(r) N] (P : V(n) ≃L[ℂ] (V(d) × V(r)))
    (T : OpenPartialHomeomorph (V(d) × N) X) (e : Chart r N)

example : ∃ a : OpenPartialHomeomorph X V(n), a = directFamilyChart P T e := ⟨_,rfl⟩

example {x : X} :
    x ∈ (directFamilyChart P T e).source ↔ x ∈ T.target ∧ (T.symm x).2 ∈ e.val.source :=
  mem_directFamilyChart_source P T e

example {z : V(n)} :
    z ∈ (directFamilyChart P T e).target ↔
      (P z).2 ∈ e.val.target ∧ ((P z).1, e.val.symm (P z).2) ∈ T.source :=
  mem_directFamilyChart_target P T e

example (x : X) : directFamilyChart P T e x = P.symm ((T.symm x).1,e.val (T.symm x).2) :=
  directFamilyChart_apply P T e x

example (z : V(n)) : (directFamilyChart P T e).symm z = T ((P z).1,e.val.symm (P z).2) :=
  directFamilyChart_symm_apply P T e z

example [IsManifold I(r) ω N] {y : V(d)} (g : Chart r N) {v : V(r)}
    (hv : v ∈ e.val.target) (hg : e.val.symm v ∈ g.val.source)
    (ht : (y,e.val.symm v) ∈ T.source) :
    canonicalTransition (directFamilyChart P T e) (directFamilyChart P T g)
      (T (y,e.val.symm v)) = chartJac e g v :=
  canonicalTransition_directFamilyChart P T e g hv hg ht

assert_no_sorry canonicalTransition_directFamilyChart

variable [ChartedSpace V(n) X] [IsManifold I(n) ω X] [IsManifold I(r) ω N]
    (hT : ContMDiffOn (I(d).prod I(r)) I(n) ω T T.source)
    (hR : ContMDiffOn I(n) (I(d).prod I(r)) ω T.symm T.target)
    (Θ : PositiveVolume n X) (y : V(d)) (hy : ∀ x, (y,x) ∈ T.source)

example : directFamilyChart P T e ∈ maximalAtlas I(n) ω X :=
  directFamilyChart_mem_maximalAtlas P T e hT hR

example : ∃ Ω : PositiveVolume r N, Ω = directFiberVolume P T hT hR Θ y hy := ⟨_,rfl⟩

example {v : V(r)} (hv : v ∈ e.val.target) :
    (directFiberVolume P T hT hR Θ y hy).density e v =
      Θ.atlasDensity (directFamilyChart P T e) (T (y,e.val.symm v)) :=
  directFiberVolume_density P T e hT hR hy Θ hv

example {v : V(r)} (hv : v ∈ e.val.target) (q : Chart n X)
    (hq : T (y,e.val.symm v) ∈ q.val.source) :
    let F := fun p : V(d) × V(r) ↦ q.val (T (p.1,e.val.symm p.2))
    ContDiffAt ℂ ω F (y,v) ∧
      (directFiberVolume P T hT hR Θ y hy).density e v =
        Complex.normSq (fderiv ℂ (F ∘ P) (P.symm (y,v))).toLinearMap.det *
          Θ.density q (F (y,v)) :=
  directFiberVolume_density_chart P T e hT hR hy Θ hv q hq

assert_no_sorry LeanGeometry.Kahler.directFamilyChart
assert_no_sorry LeanGeometry.Kahler.mem_directFamilyChart_source
assert_no_sorry LeanGeometry.Kahler.mem_directFamilyChart_target
assert_no_sorry LeanGeometry.Kahler.directFamilyChart_apply
assert_no_sorry LeanGeometry.Kahler.directFamilyChart_symm_apply
assert_no_sorry LeanGeometry.Kahler.directFamilyChart_mem_maximalAtlas
assert_no_sorry LeanGeometry.Kahler.directFiberVolume
assert_no_sorry LeanGeometry.Kahler.directFiberVolume_density
assert_no_sorry LeanGeometry.Kahler.directFiberVolume_density_chart
