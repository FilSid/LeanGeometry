module

import LeanGeometry.Bridges.Kahler.PrimitiveAtlas
import Mathlib.Util.AssertNoSorry

/-! # Global determinant equality from an open cover -/

open LeanGeometry.Kahler
open KAWA Matrix Filter MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff ComplexOrder Topology

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

example (hw : IsPositiveForm w) (Φ : Flow ℝ X) (a : ℝ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    {ι : Type*} (U : ι → Opens X)
    (hcover : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      ∃ i, (euclideanChart e).symm y ∈ U i)
    (h : ∀ i (x : U i), ∀ᵐ y ∂volume.restrict (potentialDomain (achart V x) ⊤),
      letI : Nonempty (U i) := ⟨x⟩
      let z := (euclideanModelEquiv n).symm y
      ∃ (J : Matrix (Fin n) (Fin n) ℂ) (β : Matrix (Fin d) (Fin d) ℂ),
        Function.Injective J.mulVec ∧
        let L := limUnder atTop (rescaledMetricMatrix w Φ a (achart V x.val) z)
        let W := metricMatrix (restrictClosed w (U i)) (achart V x) z
        let T := (Jᴴ * W * J).submatrix σ.symm σ.symm
        (Jᴴ * L * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0 ∧
        T.det.re = T.toBlocks₂₂.det.re * β.det.re) :
    HasHorizontalVolumeEquality w Φ a σ :=
  horizontalVolumeEquality_of_cover hw Φ a hd hm σ U hcover h

assert_no_sorry LeanGeometry.Kahler.horizontalVolumeEquality_of_cover
