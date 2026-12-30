module

import LeanGeometry.Bridges.Kahler.ShrinkerMomentDirection
import Mathlib.Util.AssertNoSorry

open Filter LeanGeometry Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section General

variable {μ : X → V →L[ℝ] ℝ} {ξ : V}

example (hμ : Continuous μ) (hK : ∀ t : ℝ, IsCompact {x | μ x ξ ≤ t}) :
    IsProperMap μ :=
  isProperMap_of_isCompact_sublevel_apply hμ hK

example [PreconnectedSpace X] [NoncompactSpace X] {u : X → ℝ}
    (hu : Continuous u) (hK : ∀ t : ℝ, IsCompact {x | u x ≤ t})
    {x : X} {t : ℝ} (ht : u x ≤ t) : t ∈ range u :=
  mem_range_of_isCompact_sublevel hu hK ht

example [FiniteDimensional ℝ V] [T2Space X] [PreconnectedSpace X]
    (hμ : Continuous μ) (hK : ∀ t : ℝ, IsCompact {x | μ x ξ ≤ t})
    (hloc : ∀ x, ∀ W ∈ 𝓝 x, ∃ U ⊆ W, x ∈ U ∧ TauCeti.IsConvexChart μ U) :
    ∃ b : ℝ, ∀ᶠ η in 𝓝 ξ,
      (∀ x, (μ x ξ + b) / 2 ≤ μ x η) ∧ (∀ x, b ≤ μ x η) ∧
      (∀ t : ℝ, IsCompact {x | μ x η ≤ t}) ∧ IsProperMap (fun x ↦ μ x η) :=
  exists_eventually_isProperMap_apply_of_isConvexChart hμ hK hloc

example [FiniteDimensional ℝ V] [T2Space Y] [ConnectedSpace Y]
    (hμ : Continuous μ) (hK : ∀ t : ℝ, IsCompact {x | μ x ξ ≤ t})
    (hloc : ∀ x, ∀ W ∈ 𝓝 x, ∃ U ⊆ W, x ∈ U ∧ TauCeti.IsConvexChart μ U)
    {p : Y → X} (hp : IsLocalHomeomorph p) (hpc : IsProperMap p) (η : V) (t : ℝ) :
    IsPreconnected {y | μ (p y) η = t} :=
  isPreconnected_level_apply_comp_of_isConvexChart hμ hK hloc hp hpc η t

end General

variable [T2Space X] [ConnectedSpace X] [NoncompactSpace X]
  {k : ℕ} {μ : X → (Fin k → ℝ) →L[ℝ] ℝ} {ξ : Fin k → ℝ} {x₀ : X}

example (hμ : Continuous μ) (hK : ∀ t : ℝ, IsCompact {x | μ x ξ ≤ t})
    (hloc : ∀ x, ∀ W ∈ 𝓝 x, ∃ U ⊆ W, x ∈ U ∧ TauCeti.IsConvexChart μ U)
    (hneg : μ x₀ ξ < 0) {W : Set (Fin k → ℝ)} (hW : W ∈ 𝓝 ξ) :
    ∃ (c : ℝ) (v : Fin k → ℤ), 0 < c ∧ Finset.univ.gcd v = 1 ∧
      (c • fun i ↦ (v i : ℝ)) ∈ W ∧ Function.Injective (circleDirection v) ∧
      let u := fun x ↦ μ x (fun i ↦ (v i : ℝ))
      u x₀ < 0 ∧ (∀ t : ℝ, IsCompact {x | u x ≤ t}) ∧ IsProperMap u ∧
      (∀ t : ℝ, 0 < t → t ∈ range u) ∧ (∀ t : ℝ, IsPreconnected {x | u x = t}) :=
  exists_primitive_moment_direction hμ hK hloc hneg hW

-- One choice of integral generator works for all connected proper covers and
-- all positive levels, with no extra surjectivity or regularity hypothesis.
example (hμ : Continuous μ) (hK : ∀ t : ℝ, IsCompact {x | μ x ξ ≤ t})
    (hloc : ∀ x, ∀ W ∈ 𝓝 x, ∃ U ⊆ W, x ∈ U ∧ TauCeti.IsConvexChart μ U)
    (hneg : μ x₀ ξ < 0) {W : Set (Fin k → ℝ)} (hW : W ∈ 𝓝 ξ)
    [T2Space Y] [ConnectedSpace Y] :
    ∃ (c : ℝ) (v : Fin k → ℤ), 0 < c ∧ (c • fun i ↦ (v i : ℝ)) ∈ W ∧
      Function.Injective (circleDirection v) ∧
      let u := fun x ↦ μ x (fun i ↦ (v i : ℝ))
      ∀ t : ℝ, 0 < t → IsCompact {x | u x = t} ∧ IsConnected {x | u x = t} ∧
        ∀ p : Y → X, IsLocalHomeomorph p → IsProperMap p →
          IsCompact {y | u (p y) = t} ∧ IsConnected {y | u (p y) = t} := by
  obtain ⟨c, v, hc, -, hw, hi, -, -, hu, hr, hl⟩ :=
    exists_primitive_moment_direction hμ hK hloc hneg hW
  refine ⟨c, v, hc, hw, hi, fun t ht ↦ ?_⟩
  obtain ⟨x, hx⟩ := hr t ht
  have hC := hu.isCompact_preimage (isCompact_singleton (x := t))
  refine ⟨hC, ⟨⟨x, hx⟩, hl t⟩, fun p hp hpc ↦ ⟨hpc.isCompact_preimage hC, ?_⟩⟩
  have hrange : IsClopen (range p) := ⟨hpc.isClosedMap.isClosed_range, hp.isOpenMap.isOpen_range⟩
  obtain ⟨y, rfl⟩ := show x ∈ range p by rw [hrange.eq_univ (range_nonempty p)]; trivial
  exact ⟨⟨y, hx⟩, isPreconnected_level_apply_comp_of_isConvexChart hμ hK hloc hp hpc
    (fun i ↦ (v i : ℝ)) t⟩

assert_no_sorry LeanGeometry.isProperMap_of_isCompact_sublevel_apply
assert_no_sorry LeanGeometry.mem_range_of_isCompact_sublevel
assert_no_sorry LeanGeometry.exists_eventually_isProperMap_apply_of_isConvexChart
assert_no_sorry LeanGeometry.isPreconnected_level_apply_comp_of_isConvexChart
assert_no_sorry LeanGeometry.exists_primitive_moment_direction
