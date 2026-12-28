module

import LeanGeometry.Bridges.Kahler.PrimitiveZero
import Mathlib.Util.AssertNoSorry

/-! # The zero-dimensional regular base -/

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Filter Set
open scoped Manifold ContDiff ComplexOrder Topology

variable {n d m r : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X]
    {π : X → Y} {i : Y → Fin m → ℂ}
local notation "V" => (Fin n → ℂ)

example [Nonempty X]
    (hregular : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      π ((euclideanChart e).symm y) ∈ regularValues n d π i) :
    ∃ x, π x ∈ regularValues n d π i :=
  exists_regular_point_of_chart_ae hregular

assert_no_sorry LeanGeometry.Kahler.exists_regular_point_of_chart_ae

example [T2Space X] [PreconnectedSpace X]
    (hπ : IsProperMap π)
    (hregular : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      π ((euclideanChart e).symm y) ∈ regularValues n 0 π i) :
    CompactSpace X :=
  compactSpace_of_zero_regular_base hπ hregular

assert_no_sorry LeanGeometry.Kahler.compactSpace_of_zero_regular_base

example [T2Space X] [PreconnectedSpace X]
    [IsManifold 𝓘(ℂ, V) ω X]
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (Φ : Flow ℝ X)
    {a : ℝ} (ha : 0 < a) {U : ℝ → X → ℝ} {g : X → ℝ}
    (hU : TendstoLocallyUniformly U g atTop) (hg : Continuous g)
    (hd : ∀ (t : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U t ∘ e.val.symm) z ∧ ∀ u v,
        Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z u v =
          Real.exp (-2 * a * t) * w.val e z ![u,v] + localDDC (U t ∘ e.val.symm) z ![u,v])
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
      let M (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone M ∧ ∀ t, 0 ≤ M t)
    (σ : Fin n ≃ Fin 0 ⊕ Fin r) (hπ : IsProperMap π)
    (hregular : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      π ((euclideanChart e).symm y) ∈ regularValues n 0 π i) :
    HasHorizontalVolumeEquality w Φ a σ :=
  horizontalVolumeEquality_of_zero_base hw Φ ha hU hg hd hm σ hπ hregular

assert_no_sorry LeanGeometry.Kahler.horizontalVolumeEquality_of_zero_base
