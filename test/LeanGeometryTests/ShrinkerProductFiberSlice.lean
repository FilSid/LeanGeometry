module

import LeanGeometry.Geometry.Kahler.ProductFiberSlice
import Mathlib.Util.AssertNoSorry

/-! A chart isometry gives an ambient immersion. The second factor is
compact once a compact immersed manifold fills a slice. -/

open LeanGeometry.Kahler KAWA Function Set
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n d m : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
  [ChartedSpace V(n) X] [ChartedSpace V(m) N]
  {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
  {σ : Fin n ≃ Fin d ⊕ Fin m} {φ : X ≃ₜ V(d) × N}

example (h : IsHolomorphicProduct w b σ φ) :
    ContMDiff I(n) (I(d).prod I(m)) ω φ :=
  h.contMDiff

assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.contMDiff

example (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w) (x : X) :
    Bijective (mfderiv I(n) (I(d).prod I(m)) φ x) :=
  h.bijective_mfderiv hw x

assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.bijective_mfderiv

variable {F : Type*} [TopologicalSpace F] [ChartedSpace V(m) F]
  [IsManifold I(m) ω F] [IsManifold I(m) ω N]
  [CompactSpace F] [ConnectedSpace F] [PreconnectedSpace X] [T2Space N] {ι : F → X}

example (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w)
    (hι : ContMDiff I(m) I(n) ω ι) (hi : ∀ x, Injective (mfderiv I(m) I(n) ι x)) :
    (∃ z, range (φ ∘ ι) = {z} ×ˢ (univ : Set N)) ∧ CompactSpace N :=
  h.compact_factor_of_injective_mfderiv hw hι hi

assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.compact_factor_of_injective_mfderiv

example (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w)
    (hι : Continuous ι)
    (hi : ∀ (g : Chart m F) (e : Chart n X) z, z ∈ g.val.target →
      ι (g.val.symm z) ∈ e.val.source →
      let j := e.val ∘ ι ∘ g.val.symm
      ContDiffAt ℂ ω j z ∧ Injective (fderiv ℂ j z)) :
    (∃ z, range (φ ∘ ι) = {z} ×ˢ (univ : Set N)) ∧ CompactSpace N :=
  h.compact_factor_of_immersion hw hι hi

assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.compact_factor_of_immersion
