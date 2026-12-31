module

public import LeanGeometry.Bridges.Kahler.RamificationProduct
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import LeanGeometry.Geometry.Complex.ReflectionUnit
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp

/-! # Transformation of the full ramification product

On an overlap, only the hyperplanes through the chosen lifts need to be
matched. The remaining factors are units. Matching the germs and their
ramification orders thus gives a single analytic unit on a neighborhood
of the lift, even where several reflecting hyperplanes intersect.
-/

public section
namespace LeanGeometry.Kahler

open Filter
open scoped Topology Manifold ContDiff

private theorem exists_analyticAt_unit_mul_prod {E ι κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] [Fintype κ] {z : E}
    (f : ι → E → ℂ) (g : κ → E → ℂ) (p : ι → Prop) (q : κ → Prop)
    (e : Subtype p ≃ Subtype q)
    (hf : ∀ i, ¬p i → AnalyticAt ℂ (f i) z ∧ f i z ≠ 0)
    (hg : ∀ j, ¬q j → AnalyticAt ℂ (g j) z ∧ g j z ≠ 0)
    (he : ∀ i : Subtype p, ∃ h : E → ℂ, AnalyticAt ℂ h z ∧ h z ≠ 0 ∧
      g (e i).val =ᶠ[𝓝 z] fun a ↦ h a * f i.val a) :
    ∃ u : E → ℂ, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧
      (fun a ↦ ∏ j, g j a) =ᶠ[𝓝 z] fun a ↦ u a * ∏ i, f i a := by
  classical
  choose h hh hn hmul using he
  let U := fun a ↦ ∏ i : Subtype p, h i a
  let F := fun a ↦ ∏ i : {i // ¬p i}, f i.val a
  let G := fun a ↦ ∏ j : {j // ¬q j}, g j.val a
  have hU : AnalyticAt ℂ U z := Finset.analyticAt_fun_prod _ fun i _ ↦ hh i
  have hF : AnalyticAt ℂ F z :=
    Finset.analyticAt_fun_prod _ fun i _ ↦ (hf i.val i.property).1
  have hG : AnalyticAt ℂ G z :=
    Finset.analyticAt_fun_prod _ fun j _ ↦ (hg j.val j.property).1
  have hU₀ : U z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hn i
  have hF₀ : F z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hf i.val i.property).2
  have hG₀ : G z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hg j.val j.property).2
  refine ⟨U * (G / F), hU.mul (hG.div hF hF₀), mul_ne_zero hU₀ (div_ne_zero hG₀ hF₀), ?_⟩
  filter_upwards [hF.continuousAt.eventually_ne hF₀, eventually_all.mpr hmul] with a hFa ha
  have hpair : (∏ j : Subtype q, g j.val a) = U a * ∏ i : Subtype p, f i.val a := by
    rw [← e.prod_comp (fun j ↦ g j.val a)]
    simp only [ha, Finset.prod_mul_distrib, U]
  dsimp only [Pi.mul_apply, Pi.div_apply]
  rw [← Fintype.prod_subtype_mul_prod_subtype q (fun j ↦ g j a),
    ← Fintype.prod_subtype_mul_prod_subtype p (fun i ↦ f i a), hpair]
  change U a * _ * G a = U a * (G a / F a) * (_ * F a)
  field_simp

variable {m n : ℕ} {H K : Type*} [Group H] [Finite H] [Group K] [Finite K]
    (ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ))
    (τ : ContRepresentation ℂ K (Fin (n + 1) → ℂ))
local notation "E" => (Fin (m + 1) → ℂ)
local notation "F" => (Fin (n + 1) → ℂ)
local notation "R" => (ContRepresentation.toRepresentation ℂ H E ρ)
local notation "S" => (ContRepresentation.toRepresentation ℂ K F τ)

/-- A holomorphic change of coordinates identifying the reflecting hyperplane
germs through the lifts and preserving the ramification orders carries the
entire ramification product to a unit multiple of the original product. -/
theorem exists_analyticAt_unit_mul_ramificationProduct
    (B : ∀ D : ↥((R).reflectingHyperplanes), ReflectionCoordinates ρ D.val)
    (B' : ∀ D : ↥((S).reflectingHyperplanes), ReflectionCoordinates τ D.val)
    {z : E} {v : F} {A : E → F}
    (hA : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F) ω A z) (hz : A z = v)
    (e : {P // P ∈ (R).reflectingHyperplanes ∧ z ∈ P} ≃
      {Q // Q ∈ (S).reflectingHyperplanes ∧ v ∈ Q})
    (hcard : ∀ P, Nat.card (linearFixingSubgroup ρ P.val) =
      Nat.card (linearFixingSubgroup τ (e P).val))
    (hmem : ∀ᶠ a in 𝓝 z, ∀ P, a ∈ P.val ↔ A a ∈ (e P).val) :
    ∃ u : E → ℂ, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧
      (fun a ↦ ramificationProduct τ B' (A a)) =ᶠ[𝓝 z] fun a ↦ u a * ramificationProduct ρ B a := by
  let s := Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ (R).reflectingHyperplanes) (z ∈ ·)
  let t := Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ (S).reflectingHyperplanes) (v ∈ ·)
  let f := fun (D : ↥((R).reflectingHyperplanes)) (a : E) ↦
    ((B D).e a).1 ^ (Nat.card (linearFixingSubgroup ρ D.val) - 1)
  let g := fun (D : ↥((S).reflectingHyperplanes)) (a : E) ↦
    ((B' D).e (A a)).1 ^ (Nat.card (linearFixingSubgroup τ D.val) - 1)
  refine exists_analyticAt_unit_mul_prod f g (fun D ↦ z ∈ D.val) (fun D ↦ v ∈ D.val)
    ((s.trans e).trans t.symm) ?_ ?_ ?_
  · intro D hD
    have hl := ((ContinuousLinearMap.fst ℂ ℂ D.val).comp (B D).e.toContinuousLinearMap).analyticAt z
    exact ⟨hl.pow _, pow_ne_zero _ (mt ((B D).fst_eq_zero_iff z).mp hD)⟩
  · intro D hD
    have hl := ((ContinuousLinearMap.fst ℂ ℂ D.val).comp
      (B' D).e.toContinuousLinearMap).analyticAt (A z)
    have ha := hA.contMDiffAt.contDiffAt.analyticAt
    exact ⟨(hl.comp ha).pow _, pow_ne_zero _ (mt ((B' D).fst_eq_zero_iff (A z)).mp
      (by rwa [hz]))⟩
  · intro i
    let j := t.symm (e (s i))
    obtain ⟨h, hh, hn, he⟩ := (B i.val).exists_analyticAt_unit_mul_fst (B' j.val)
      i.property hA (hmem.mono fun _ h ↦ (h (s i)).mp)
    let k := Nat.card (linearFixingSubgroup ρ i.val.val) - 1
    have hk : Nat.card (linearFixingSubgroup τ j.val.val) - 1 = k :=
      congrArg (· - 1) (hcard (s i)).symm
    refine ⟨fun a ↦ h a ^ k, hh.pow k, pow_ne_zero k hn, ?_⟩
    filter_upwards [he] with a ha
    change ((B' j.val).e (A a)).1 ^ (Nat.card (linearFixingSubgroup τ j.val.val) - 1) =
      h a ^ k * ((B i.val).e a).1 ^ k
    rw [hk, show ((B' j.val).e (A a)).1 = h a * ((B i.val).e a).1 from ha, mul_pow]

end LeanGeometry.Kahler
