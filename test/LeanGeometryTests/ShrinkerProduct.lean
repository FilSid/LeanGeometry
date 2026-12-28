module

import LeanGeometry.Geometry.Kahler.HolomorphicProduct
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)

variable {n m k : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
  [ChartedSpace V(n) X] [ChartedSpace V(m) N]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [IsManifold 𝓘(ℂ, V(m)) ω N]
  {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
  {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}

example (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w) (hb : IsPositiveForm b)
    (e : Chart n X) (g : Chart m N) {z : V(n)} (hz : z ∈ e.val.target)
    (hg : (φ (e.val.symm z)).2 ∈ g.val.source) :
    let p := fun y ↦ g.val (φ (e.val.symm y)).2
    ContDiffAt ℂ ω p z ∧ ∀ u v : V(n), hw.ricci.val e z ![u,v] =
      hb.ricci.val g (p z) ![fderiv ℂ p z u, fderiv ℂ p z v] :=
  ⟨h.snd_contDiffAt e g hz hg, h.ricci_apply hw hb e g hz hg⟩

-- Start with a point, allowing any atlas and both endpoint dimensions.
example [CompactSpace N] (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w)
    (hb : IsPositiveForm b) (p : X)
    (hp : ∀ v : V(n), v ≠ 0 →
      0 < hw.ricci.val (achart V(n) p) (chartAt V(n) p p) ![v, Complex.I • v]) :
    k = 0 ∧ CompactSpace X := by
  have hz := (chartAt V(n) p).map_source (mem_chart_source V(n) p)
  exact ⟨h.eq_zero_of_ricci_pos hw hb (achart V(n) p) hz hp,
    h.compactSpace_of_ricci_pos hw hb ⟨achart V(n) p, _, hz, hp⟩⟩

assert_no_sorry LeanGeometry.Kahler.productMatrix
assert_no_sorry LeanGeometry.Kahler.productCoordinates
assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct
assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.snd_contDiffAt
assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.ricci_apply
assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.eq_zero_of_ricci_pos
assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.compactSpace_of_ricci_pos
