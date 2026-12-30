module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleReduction
import LeanGeometry.Bridges.Kahler.ShrinkerFiniteCover
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler MulAction
open scoped Manifold ContDiff

universe u

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]

section

variable (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (y : X) (e : Chart n X), y ∈ e.val.source →
      HasDerivAt (fun t ↦ e.val (Circle.exp t • y)) (Complex.I • hw.chartGradient f e (e.val y)) 0)

include hgen

example (g : Circle) (x : X) : f (g • x) = f x :=
  hw.potential_circle_smul f hgen g x

assert_no_sorry IsPositiveForm.potential_circle_smul

example (t : ℝ) : SubMulAction Circle X := hw.circleLevel f hgen t

assert_no_sorry IsPositiveForm.circleLevel

example (x : X) (t : ℝ) : x ∈ hw.circleLevel f hgen t ↔ f x = t :=
  hw.mem_circleLevel f hgen

assert_no_sorry IsPositiveForm.mem_circleLevel

variable [T2Space X] [ConnectedSpace X]
    (hhol : ∀ a : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun y : X ↦ a • y))
    (hc : ∀ c, IsCompact {z | f z ≤ c}) (t : ℝ)
    (hquot : SimplyConnectedSpace (orbitRel.Quotient Circle (hw.circleLevel f hgen t)))
    (hlevel : ∀ (Y : Type u) [TopologicalSpace Y] [T3Space Y]
      [LocallyPathConnectedSpace Y] [SimplyConnectedSpace Y] (p : Y → X),
      IsCoveringMap p → Function.Surjective p → IsPreconnected {z | f (p z) = t})

include hhol hc hquot hlevel

example [LocallyPathConnectedSpace {z | f z = t}] : SimplyConnectedSpace X :=
  hw.simplyConnectedSpace_of_circle_reduction f hgen hhol hc t hquot hlevel

assert_no_sorry IsPositiveForm.simplyConnectedSpace_of_circle_reduction

example (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) f t) : SimplyConnectedSpace X :=
  hw.simplyConnectedSpace_of_regular_circle_reduction f hgen hhol hc t hquot hlevel hreg

assert_no_sorry IsPositiveForm.simplyConnectedSpace_of_regular_circle_reduction

end

-- The perturbed Hamiltonian can differ from the soliton potential. Properness
-- of the covering transfers its compact sublevels to the lifted Hamiltonian.
example [T3Space X] [ConnectedSpace X] {a : ℝ} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    (hs : IsKahlerRicciShrinker w f a) (H : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (y : X) (e : Chart n X), y ∈ e.val.source →
      HasDerivAt (fun t ↦ e.val (Circle.exp t • y))
        (Complex.I • hs.positive.chartGradient H e (e.val y)) 0)
    (hhol : ∀ a : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun y : X ↦ a • y))
    (hc : ∀ c, IsCompact {z | H z ≤ c}) (t : ℝ)
    (hreg : ∀ x, H x = t → mvfderiv 𝓘(ℝ, Fin n → ℂ) H x ≠ 0)
    (hquot : SimplyConnectedSpace (orbitRel.Quotient Circle (hs.positive.circleLevel H hgen t)))
    (hlevel : ∀ (Y : Type u) [TopologicalSpace Y] [T3Space Y]
      [LocallyPathConnectedSpace Y] [SimplyConnectedSpace Y] (p : Y → X),
      IsCoveringMap p → Function.Surjective p → (∀ c, IsCompact {z | H (p z) ≤ c}) →
      IsConnected {z | H (p z) = t}) :
    SimplyConnectedSpace X := by
  refine hs.positive.simplyConnectedSpace_of_regular_circle_reduction H hgen hhol hc t hquot ?_ ?_
  · intro Y _ _ _ _ p hp hsurj
    exact (hlevel Y p hp hsurj fun c ↦
      (hs.isProperMap_cover hp).isCompact_preimage (hc c)).isPreconnected
  · exact TauCeti.isRegularValue_iff.mpr fun x hx ↦
      TauCeti.isRegularPoint_iff_mvfderiv_ne_zero.mpr (hreg x hx)
