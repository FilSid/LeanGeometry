module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitEquations
import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitDifferential
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set Topology
open KAWA MulAction
open scoped Manifold ContDiff Classical

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (n + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin n → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

local notation "J" => (H ⊕ H → Option (Fin n))
local notation "Y" => (J → ℂ)

example :
    letI := C.finite
    letI := Fintype.ofFinite H
    ∃ (P : Q → Y) (W : Set Y) (s : Finset (MvPolynomial J ℂ)),
      IsOpen W ∧
      (∀ y ∈ W, (∀ p ∈ s, MvPolynomial.aeval y p = 0) ↔ ∃! q : C.V, P q.val = y) ∧
      ∀ z ∈ C.U, orbitStabilizer (C.proj z) = ⊥ →
        ∃ G : Y → E, ContDiffAt ℂ ω G (P (C.proj z)) ∧
          ∀ᶠ u in 𝓝 z, G (P (C.proj u)) = u := by
  let := C.finite
  let := Fintype.ofFinite H
  obtain ⟨P, W, s, he, hP, ho, hs, -⟩ := C.exists_orbitMoments_image_eq_zeroLocus
  refine ⟨P, W, s, ho, ?_, ?_⟩
  · intro y hy
    constructor
    · intro h
      obtain ⟨q, hq, rfl⟩ := (show y ∈ P '' C.V from hs.symm ▸ ⟨hy, h⟩)
      exact ⟨⟨q, hq⟩, rfl, fun r hr ↦ he.injective hr⟩
    · rintro ⟨q, rfl, -⟩
      have h : P q.val ∈ P '' C.V := mem_image_of_mem P q.property
      rw [hs] at h
      exact h.2
  · intro z hz hf
    obtain ⟨G, hG, hi⟩ := C.exists_leftInverse_orbitMoments_of_free hz hf
    refine ⟨G, by rwa [hP z hz], ?_⟩
    filter_upwards [C.isOpen_U.mem_nhds hz, hi] with u hu hh
    rw [hP u hu, hh]

assert_no_sorry exists_orbitMoments_image_eq_zeroLocus

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
