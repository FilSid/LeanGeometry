module

import LeanGeometry.Geometry.Kahler.ProperSubmersionFiber
import Mathlib.Util.AssertNoSorry

open Function KAWA LeanGeometry.Kahler Set
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

example {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] {Z : X → ι → E}
    {G : X → ℝ} {a : ℝ} (hG : IsProperMap G) (hZ : Continuous Z)
    (hn : ∀ x, 2 * G x = a * ∑ i, ‖Z x i‖ ^ 2) : IsProperMap Z :=
  isProperMap_of_proper_norm_sq hG hZ hn

variable [ChartedSpace V(n) X] [IsManifold I(n) ω X]
    [ChartedSpace V(d) Y] [IsManifold I(d) ω Y]

example {Z : X → Y} {x : X} (hh : ContMDiffAt I(n) I(d) ω Z x)
    (hs : Surjective (mfderiv I(n) I(d) Z x)) :
    ∃ U, x ∈ U ∧ IsOpen U ∧ ∀ y, IsPreconnected (U ∩ Z ⁻¹' {y}) :=
  exists_isOpen_preconnected_slices_of_holomorphic_submersion hh hs

example [Nonempty X] [PreconnectedSpace Y]
    {Z : X → Y} (hZ : IsProperMap Z) (hh : ContMDiff I(n) I(d) ω Z)
    (hs : ∀ x, Surjective (mfderiv I(n) I(d) Z x)) : Surjective Z :=
  surjective_of_proper_holomorphic_submersion hZ hh hs

variable {Z : X → V(d)}

example [T2Space X] [PreconnectedSpace X] (hZ : IsProperMap Z)
    (hh : ContMDiff I(n) I(d) ω Z) (hs : ∀ x, Surjective (mfderiv I(n) I(d) Z x))
    (y : V(d)) : IsPreconnected (Z ⁻¹' {y}) :=
  isPreconnected_fiber_of_holomorphic_submersion hZ hh hs y

example [T2Space X] [PreconnectedSpace X] (hZ : IsProperMap Z)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Surjective (fderiv ℂ (Z ∘ e.val.symm) z)) (y : V(d)) :
    IsPreconnected (Z ⁻¹' {y}) :=
  isPreconnected_fiber_of_chart_submersion hZ hh hs y

-- The radial potential and the submersion conclusion give compact connected fibers.
example [T3Space X] [ConnectedSpace X] {G : X → ℝ} {a : ℝ} (hG : IsProperMap G)
    (hn : ∀ x, 2 * G x = a * ∑ i, ‖Z x i‖ ^ 2) (hh : ContMDiff I(n) I(d) ω Z)
    (hs : ∀ x, Surjective (mfderiv I(n) I(d) Z x)) (y : V(d)) :
    IsCompact (Z ⁻¹' {y}) ∧ IsConnected (Z ⁻¹' {y}) := by
  have hp := isProperMap_of_proper_norm_sq hG hh.continuous hn
  exact ⟨hp.isCompact_preimage isCompact_singleton,
    preimage_singleton_nonempty.mpr (surjective_of_proper_holomorphic_submersion hp hh hs y),
    isPreconnected_fiber_of_holomorphic_submersion hp hh hs y⟩

assert_no_sorry LeanGeometry.Kahler.isProperMap_of_proper_norm_sq
assert_no_sorry LeanGeometry.Kahler.exists_isOpen_preconnected_slices_of_holomorphic_submersion
assert_no_sorry LeanGeometry.Kahler.surjective_of_proper_holomorphic_submersion
assert_no_sorry LeanGeometry.Kahler.isPreconnected_fiber_of_holomorphic_submersion
assert_no_sorry LeanGeometry.Kahler.isPreconnected_fiber_of_chart_submersion
