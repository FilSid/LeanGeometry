module

public import LeanGeometry.Geometry.Complex.ReflectionPower
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-! # Holomorphic descent through a normal power

On an open set the pullback detects holomorphicity even on the branch.
In a complex line the normal component either vanishes locally, in which
case the power fixes the line locally, or has an isolated zero, which is
removable by continuity. Osgood's theorem gives joint analyticity.
-/

public section
namespace LeanGeometry

open Filter Set
open scoped Manifold ContDiff Topology

variable {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

private theorem analyticOnNhd_of_differentiable_curves {V : Set F} {f : F → Y}
    (ho : IsOpen V) (hc : ContinuousOn f V)
    (hl : ∀ γ : ℂ → F, Differentiable ℂ γ → ∀ t, γ t ∈ V → DifferentiableAt ℂ (f ∘ γ) t) :
    AnalyticOnNhd ℂ f V := by
  let e := (Module.finBasis ℂ F).equivFunL
  have ha : AnalyticOnNhd ℂ (f ∘ e.symm) (e.symm ⁻¹' V) := by
    have hc' := hc.comp e.symm.continuous.continuousOn (mapsTo_preimage _ _)
    refine hc'.analyticOnNhd_of_differentiableAt_update (ho.preimage e.symm.continuous) ?_
    intro y hy i
    refine hl (e.symm ∘ Function.update y i) (fun z ↦ e.symm.differentiableAt.comp z
      (hasFDerivAt_update y z).differentiableAt) (y i) ?_
    rwa [Function.comp_apply, Function.update_eq_self]
  have he : (f ∘ e.symm) ∘ e = f := funext fun z ↦ congrArg f (e.symm_apply_apply z)
  intro z hz
  have h : e z ∈ e.symm ⁻¹' V := by rwa [mem_preimage, e.symm_apply_apply]
  exact he ▸ (ha _ h).comp (e.analyticAt z)

/-- The normal power detects holomorphicity on the image of any open set.
Continuity downstairs follows from openness of the power map. -/
theorem analyticOnNhd_of_comp_normalPowerMap {r : ℕ} (hr : 0 < r) {U : Set (ℂ × F)}
    {f : ℂ × F → Y} (ho : IsOpen U) (hd : DifferentiableOn ℂ (f ∘ normalPowerMap r) U) :
    AnalyticOnNhd ℂ f (normalPowerMap r '' U) := by
  let : NeZero r := ⟨hr.ne'⟩
  let : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hq : IsOpenQuotientMap (normalPowerMap (F := F) r) :=
    (Complex.isOpenQuotientMap_pow r).prodMap (Homeomorph.refl F).isOpenQuotientMap
  have hv := hq.isOpenMap U ho
  have hc : ContinuousOn f (normalPowerMap r '' U) := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hq.continuousAt_comp_iff.mp (hd.continuousOn.continuousAt
      (ho.mem_nhds hp))).continuousWithinAt
  have hreg : ∀ p ∈ normalPowerMap r '' U, p.1 ≠ 0 → DifferentiableAt ℂ f p := by
    rintro _ ⟨p, hp, rfl⟩ hn
    have hn' : p.1 ≠ 0 := fun h ↦ hn (by rw [normalPowerMap, h, zero_pow hr.ne'])
    have hi := isLocalDiffeomorphAt_normalPowerMap (p := p) hr.ne' hn'
    exact ((hi.mdifferentiableAt_comp_iff (I' := 𝓘(ℂ, Y)) (g := f) (by simp)).mp
      (hd.differentiableAt (ho.mem_nhds hp)).mdifferentiableAt).differentiableAt
  refine analyticOnNhd_of_differentiable_curves hv hc ?_
  intro γ hγ t ht
  rcases (hγ.fst.analyticAt t).eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · have hfix : ∀ᶠ z in 𝓝 t, normalPowerMap r (γ z) = γ z := by
      filter_upwards [hz] with z h
      exact Prod.ext (by change (γ z).1 ^ r = (γ z).1; rw [h, zero_pow hr.ne']) rfl
    have hm : γ t ∈ U := by
      obtain ⟨p, hp, he⟩ := ht
      rw [← he]
      have h : p.1 ^ r = 0 := (congrArg Prod.fst he).trans hz.self_of_nhds
      have he' : normalPowerMap r p = p :=
        Prod.ext (h.trans ((pow_eq_zero_iff hr.ne').mp h).symm) rfl
      rwa [he']
    exact ((hd.differentiableAt (ho.mem_nhds hm)).comp t (hγ t)).congr_of_eventuallyEq
      (hfix.mono fun z h ↦ congrArg f h.symm)
  · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      ((hc.continuousAt (hv.mem_nhds ht)).comp (hγ t).continuousAt)).differentiableAt
    filter_upwards [hn, (hγ t).continuousAt.continuousWithinAt.preimage_mem_nhdsWithin
      (hv.mem_nhds ht)] with z hz hm
    exact (hreg (γ z) hm hz).comp z (hγ z)

namespace ReflectionCoordinates

variable {H : Type*} [Group H] [Finite H] {ρ : ContRepresentation ℂ H F}
    {D : Submodule ℂ F} (B : ReflectionCoordinates ρ D)

/-- Holomorphicity on the quotient expressed in the original vector space
follows from holomorphicity on any open set of lifts. -/
theorem analyticOnNhd_of_comp_normalPower {U : Set F} {f : F → Y}
    (ho : IsOpen U) (hd : DifferentiableOn ℂ (f ∘ B.normalPower) U) :
    AnalyticOnNhd ℂ f (B.normalPower '' U) := by
  let r := Nat.card (linearFixingSubgroup ρ D)
  have he : (f ∘ B.e.symm) ∘ normalPowerMap r = (f ∘ B.normalPower) ∘ B.e.symm := by
    funext p
    simp only [Function.comp_apply, normalPower, powerMap, normalPowerMap,
      ContinuousLinearEquiv.apply_symm_apply, r]
  have hd' : DifferentiableOn ℂ ((f ∘ B.e.symm) ∘ normalPowerMap r) (B.e.symm ⁻¹' U) := by
    rw [he]
    exact hd.comp B.e.symm.differentiableOn (mapsTo_preimage _ _)
  have ha := analyticOnNhd_of_comp_normalPowerMap Nat.card_pos
    (ho.preimage B.e.symm.continuous) hd'
  rintro _ ⟨z, hz, rfl⟩
  have hm : B.e (B.normalPower z) ∈ normalPowerMap r '' (B.e.symm ⁻¹' U) :=
    ⟨B.e z, by rwa [mem_preimage, B.e.symm_apply_apply], (B.map_normalPower z).symm⟩
  have h : (f ∘ B.e.symm) ∘ B.e = f := funext fun p ↦ congrArg f (B.e.symm_apply_apply p)
  exact h ▸ (ha _ hm).comp (B.e.analyticAt _)

/-- An upstairs holomorphic map factors holomorphically if its values agree
whenever two points of the domain differ by an element fixing the hyperplane.
The domain need not contain complete orbits. -/
theorem exists_analyticOnNhd_normalPower {U : Set F} {f : F → Y}
    (ho : IsOpen U) (hd : DifferentiableOn ℂ f U)
    (hi : ∀ (g : linearFixingSubgroup ρ D) (z : F), z ∈ U → ρ g.val z ∈ U →
      f (ρ g.val z) = f z) :
    ∃ g : F → Y, AnalyticOnNhd ℂ g (B.normalPower '' U) ∧ EqOn (g ∘ B.normalPower) f U := by
  let g := f ∘ Function.invFunOn B.normalPower U
  have he : EqOn (g ∘ B.normalPower) f U := by
    intro z hz
    have hm := Function.invFunOn_apply_mem (f := B.normalPower) hz
    obtain ⟨a, ha⟩ := (B.normalPower_eq_iff z _).mp
      (Function.invFunOn_apply_eq (f := B.normalPower) hz).symm
    exact (congrArg f ha).symm.trans (hi a z hz (ha.symm ▸ hm))
  exact ⟨g, B.analyticOnNhd_of_comp_normalPower ho (hd.congr he), he⟩

end ReflectionCoordinates
end LeanGeometry
