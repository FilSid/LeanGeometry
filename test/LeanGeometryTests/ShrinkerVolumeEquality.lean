module

import LeanGeometry.Bridges.Kahler.VolumeEquality
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Filter Set MeasureTheory
open scoped Manifold ContDiff ComplexOrder Topology

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "Eu" => euclideanModelEquiv n

example (w : ↥(closedForms n X)) (Φ : Flow ℝ X) (a : ℝ) (σ : Fin n ≃ Fin d ⊕ Fin r) :
    HasHorizontalVolumeEquality w Φ a σ ↔
  ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
    let z := (euclideanModelEquiv n).symm y
    ∃ (J : Matrix (Fin n) (Fin n) ℂ) (β : Matrix (Fin d) (Fin d) ℂ),
      Function.Injective J.mulVec ∧
      let L := limUnder atTop (rescaledMetricMatrix w Φ a e z)
      let T := (Jᴴ * metricMatrix w e z * J).submatrix σ.symm σ.symm
      (Jᴴ * L * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0 ∧
      T.det.re = T.toBlocks₂₂.det.re * β.det.re := by
  rfl

variable (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    {σ : Fin n ≃ Fin d ⊕ Fin r} (hv : HasHorizontalVolumeEquality w Φ a σ)

include hR hγ hd hv

example (e : Chart n X) :
    ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      let z := (euclideanModelEquiv n).symm y
      let L := limUnder atTop (rescaledMetricMatrix w Φ a e z)
      let P := (metricMatrix w e z)⁻¹ * L
      P ^ 2 = P ∧ P.trace = (d : ℂ) := by
  exact hs.ae_projection_of_volume_eq hR Φ hγ hd hv e

example [PreconnectedSpace X]
    (hp : ∃ (e : Chart n X) (z : V), z ∈ e.val.target ∧
      ∀ v : V, v ≠ 0 → 0 < hs.positive.ricci.val e z ![v, Complex.I • v])
    {Y : Type*} [TopologicalSpace Y] {π : X → Y} (hπ : IsProperMap π)
    (ho : Function.Surjective π) (b : OpenPartialHomeomorph Y (Fin d → ℂ))
    {y : Y} (hy : y ∈ b.source) :
    CompactSpace X := by
  exact hs.compactSpace_of_ae_volume_eq hR Φ hγ hd hv hp hπ ho b hy

assert_no_sorry LeanGeometry.Kahler.HasHorizontalVolumeEquality
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.ae_projection_of_volume_eq
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.compactSpace_of_ae_volume_eq
