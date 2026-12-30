module

public import LeanGeometry.Bridges.Kahler.ShrinkerFiniteCover
import LeanGeometry.Bridges.Kahler.ShrinkerCover
import LeanGeometry.Bridges.Kahler.DiracFixedPoint

/-! # Simple connectivity of compact Kähler shrinkers

Properness of the universal covering makes its total space compact. Apply the weighted
Dirac obstruction to a prime-order deck action on that entire shrinker.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

/-- Every compact connected Kähler shrinker is simply connected. -/
theorem simplyConnectedSpace_of_compact (hs : IsKahlerRicciShrinker w f a) :
    SimplyConnectedSpace X := by
  obtain ⟨Y, top, reg, path, sc, p, hp, hsurj⟩ :=
    exists_simplyConnected_cover_of_chartedSpace (Fin n → ℂ) X
  let : CompactSpace Y := ⟨(hs.isProperMap_cover hp).isCompact_preimage isCompact_univ⟩
  refine simplyConnectedSpace_of_no_prime_order_deck hp hsurj
    (hs.isProperMap_comp_cover hp) ?_
  intro d hd hprime hfree
  let L := hp.isLocalHomeomorph
  let : ChartedSpace (Fin n → ℂ) Y := L.chartedSpaceComap
  let : IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y := L.isManifold_chartedSpaceComap
  have hdi (y : Y) : p (d.symm y) = p y := by
    rw [← hd (d.symm y), d.apply_symm_apply]
  have hl := hs.lift_cover hp
  exact hl.positive.not_free_of_ricci_add_ddC_eq_of_preserves_potential
    hl.scale_pos hl.equation hprime.one_lt (contMDiff_deck L d hd)
    (contMDiff_deck L d.symm hdi) (liftPotential_deck_apply L f d hd)
    (fun e q _ ↦ liftClosed_deck_chart L w d hd e q) hfree

end LeanGeometry.Kahler.IsKahlerRicciShrinker
