module

public import LeanGeometry.Geometry.Kahler.RicciShrinker
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import LeanGeometry.Bridges.Kahler.ShrinkerZeroProduct
import LeanGeometry.Bridges.Kahler.ShrinkerCover
import LeanGeometry.Bridges.Kahler.ShrinkerProper
import LeanGeometry.Geometry.Kahler.HorizontalBackwardDeckLift
import LeanGeometry.Topology.ShrinkerCoverTopology
import LeanGeometry.Geometry.Kahler.GradientMonotonicity

/-! # A free compact action from a nontrivial fundamental group

The potential is proper on the universal cover in the lifted metric.
A deck map of prime order preserves the actual zero fiber of the rescaled
limit, where the restricted potential and metric form a compact shrinker.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA
open scoped ContDiff Manifold

universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

/-- Failure of simple connectivity produces a free action of prime order
by holomorphic isometries preserving a compact shrinker potential. -/
theorem exists_free_compact_action_of_not_simplyConnected (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) (hns : ¬ SimplyConnectedSpace X) :
    ∃ m : ℕ, m ≤ n ∧ ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T3Space Y)
      (_ : CompactSpace Y) (_ : ConnectedSpace Y) (_ : ChartedSpace V(m) Y)
      (_ : IsManifold I(m) ω Y) (b : ↥(closedForms m Y))
      (F : C^∞⟮𝓘(ℝ, V(m)), Y; ℝ⟯) (hb : IsKahlerRicciShrinker b F a) (E : Y ≃ₜ Y),
      (∀ (g : Chart m Y) z, z ∈ g.val.target →
        ∀ v, 0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
      Nat.Prime (orderOf E) ∧ (∀ i : ℕ, ¬ orderOf E ∣ i → ∀ y, (E ^ i) y ≠ y) ∧
      (∀ (i : ℕ) y, F ((E ^ i) y) = F y) ∧
      (∀ i : ℕ, ContMDiff I(m) I(m) ω (E ^ i) ∧ ContMDiff I(m) I(m) ω (E ^ i).symm) ∧
      ∀ (i : ℕ) (e q : Chart m Y) z, z ∈ e.val.target →
        (E ^ i) (e.val.symm z) ∈ q.val.source →
        let H := q.val ∘ (E ^ i) ∘ e.val.symm
        ContDiffAt ℂ ω H z ∧ ∀ u v, b.val e z ![u,v] =
          b.val q (H z) ![fderiv ℂ H z u, fderiv ℂ H z v] := by
  obtain ⟨Y, t, h3, hpath, hsc, p, hp, honto⟩ :=
    exists_simplyConnected_cover_of_chartedSpace V(n) X
  let L := hp.isLocalHomeomorph
  let := L.chartedSpaceComap (H := V(n))
  let := L.isManifold_chartedSpaceComap (I := I(n)) (n := ω)
  have hs' := hs.lift_cover hp
  have hR' := hs.ricci_nonneg_lift_cover hp hR
  have hproper : IsProperMap ((f : X → ℝ) ∘ p) :=
    hs'.isProperMap (hs'.positive.scalar_nonneg_of_ricci_nonneg hR')
  have hninj : ¬ Function.Injective p := by
    intro hinj
    let e := L.toHomeomorphOfBijective ⟨hinj, honto⟩
    exact hns (e.toHomotopyEquiv.simplyConnectedSpace_iff.mp hsc)
  obtain ⟨D, hD, hprime, hfree⟩ := exists_prime_order_deck_of_not_injective hp
    (finite_fiber_of_isProperMap_comp hp hproper) hninj
  obtain ⟨c, Φ, G, d, Z, -, hγ, hl, hn, hcomp, hconn, C, hm, b, F, σ, φ, hb, hF, hr,
    -, -, P, A, hA, hpair⟩ := hs'.exists_zero_fiber_product hR'
  let := C
  obtain ⟨E, -, -, he, hfreeE, hf, hmE, hi⟩ :=
    exists_zero_fiber_deck_of_lift L hs.positive f Φ hγ hl hs.scale_pos.ne' hn
      (b := b) A hA hpair D hD hprime hfree
  refine ⟨n - d, Nat.sub_le _ _, {y // Z y = 0}, inferInstance, inferInstance,
    hcomp, hconn, C, hm, b, F, hb, E, hr, he, hfreeE, ?_, hmE, hi⟩
  exact fun i y ↦ (hF _).trans ((hf i y).trans (hF y).symm)

end LeanGeometry.Kahler.IsKahlerRicciShrinker
