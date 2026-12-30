module

public import LeanGeometry.Geometry.Complex.FiniteLinearStabilizer
public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.RingTheory.RootsOfUnity.PowFiber
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Normal coordinates for a reflecting hyperplane

In the transverse linear representation of a finite stabilizer, the subgroup fixing
a reflecting hyperplane pointwise acts faithfully on the normal line. Its orbits
are the fibers of a complex power in that line.
-/

public section
namespace LeanGeometry

open Set MulAction

variable {H E : Type*} [Group H] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : ContRepresentation ℂ H E) (D : Submodule ℂ E)
local notation "K" => (linearFixingSubgroup ρ D)
local notation "r" => (Nat.card K)

/-- Linear coordinates separating the normal character from the fixed directions. -/
structure ReflectionCoordinates where
  e : E ≃L[ℂ] ℂ × D
  χ : K ≃* rootsOfUnity r ℂ
  map_subtype : ∀ w : D, e w.val = (0, w)
  map_action : ∀ (g : K) (z : E), e (ρ g.val z) = (χ g • (e z).1, (e z).2)

variable [Finite H]

private theorem exists_invariant_projection :
    ∃ P : E →ₗ[ℂ] D, (∀ w : D, P w.val = w) ∧
      ∀ (g : K) (z : E), P (ρ g.val z) = P z := by
  let := Fintype.ofFinite K
  obtain ⟨p, hp⟩ := D.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr D.subtype_injective)
  let P := (Fintype.card K : ℂ)⁻¹ • ∑ g : K, p.comp (ρ g.val).toLinearMap
  have hP (z : E) : P z = (Fintype.card K : ℂ)⁻¹ • ∑ g : K, p (ρ g.val z) := by
    simp [P, LinearMap.sum_apply]
  refine ⟨P, ?_, ?_⟩
  · intro w
    have he (g : K) : p (ρ g.val w.val) = w := by
      have hf : ρ g.val w.val = w.val := (mem_linearFixingSubgroup ρ).mp g.property w.property
      rw [hf]
      exact LinearMap.congr_fun hp w
    rw [hP]
    simp only [he, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') _
  · intro g z
    rw [hP, hP]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h ↦ ?_
    change p (ρ h.val (ρ g.val z)) = p (ρ (h.val * g.val) z)
    rw [map_mul]
    rfl

private theorem exists_rootsOfUnity_equiv {A : Type*} [Group A] [Finite A]
    (f : A →* ℂ) (hi : Function.Injective f) :
    ∃ χ : A ≃* rootsOfUnity (Nat.card A) ℂ, ∀ g : A, ((χ g : ℂˣ) : ℂ) = f g := by
  let : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  let F := f.toHomUnits.codRestrict (rootsOfUnity (Nat.card A) ℂ) fun g ↦ by
    rw [mem_rootsOfUnity, ← map_pow, pow_card_eq_one', map_one]
  have hF : Function.Injective F := fun _ _ h ↦ hi
    (congrArg (fun ζ : rootsOfUnity (Nat.card A) ℂ ↦ ((ζ : ℂˣ) : ℂ)) h)
  have hb : Function.Bijective F := (Nat.bijective_iff_injective_and_card F).mpr
    ⟨hF, le_antisymm (Nat.card_le_card_of_injective F hF) (card_rootsOfUnity ℂ _)⟩
  exact ⟨MulEquiv.ofBijective F hb, fun _ ↦ rfl⟩

/-- The pointwise stabilizer of any complex hyperplane in a faithful finite
linear representation acts by all roots of unity of its order in the normal line. -/
theorem nonempty_reflectionCoordinates [FiniteDimensional ℂ E] (hi : Function.Injective ρ)
    (hD : Module.finrank ℂ (E ⧸ D) = 1) : Nonempty (ReflectionCoordinates ρ D) := by
  obtain ⟨ℓ, hℓ, hk⟩ := D.exists_dual_ker_eq_of_finrank_quotient_eq_one hD
  obtain ⟨P, hp, hp'⟩ := exists_invariant_projection ρ D
  have hj : Function.Injective (ℓ.prod P) := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro z hz
    have h : (ℓ z, P z) = (0, 0) := hz
    have hd : z ∈ D := hk ▸ (show z ∈ LinearMap.ker ℓ from congrArg Prod.fst h)
    exact congrArg Subtype.val ((hp ⟨z, hd⟩).symm.trans (congrArg Prod.snd h))
  have hr : Module.finrank ℂ E = Module.finrank ℂ (ℂ × D) := by
    rw [Module.finrank_prod, Module.finrank_self, ← hD, D.finrank_quotient_add_finrank]
  let e := (LinearEquiv.ofBijective (ℓ.prod P)
    ⟨hj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hj⟩).toContinuousLinearEquiv
  obtain ⟨v, hv⟩ := (ℓ.surjective_or_eq_zero.resolve_right hℓ) 1
  have hl (g : K) (z : E) : ℓ (ρ g.val z) = ℓ (ρ g.val v) * ℓ z := by
    have hd : z - ℓ z • v ∈ D := by
      rw [← hk, LinearMap.mem_ker, map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]
    have hf : ρ g.val (z - ℓ z • v) = z - ℓ z • v :=
      (mem_linearFixingSubgroup ρ).mp g.property hd
    have he := congrArg ℓ hf
    rw [map_sub, map_smul, map_sub, map_smul, map_sub, map_smul, hv, smul_eq_mul, smul_eq_mul,
      mul_one, sub_self, sub_eq_zero, mul_comm] at he
    exact he
  let f : K →* ℂ :=
    { toFun g := ℓ (ρ g.val v)
      map_one' := by change ℓ (ρ 1 v) = 1; rw [map_one]; exact hv
      map_mul' g h := by
        change ℓ (ρ (g.val * h.val) v) = _
        rw [map_mul]
        exact hl g (ρ h.val v) }
  have hi' : Function.Injective f := by
    intro g h he
    apply Subtype.ext
    apply hi
    apply ContinuousLinearMap.ext
    intro z
    apply hj
    exact Prod.ext (by rw [LinearMap.prod_apply, LinearMap.prod_apply]
                       exact (hl g z).trans ((congrArg (· * ℓ z) he).trans (hl h z).symm))
      ((hp' g z).trans (hp' h z).symm)
  obtain ⟨χ, hχ⟩ := exists_rootsOfUnity_equiv f hi'
  refine ⟨e, χ, fun w ↦ ?_, fun g z ↦ ?_⟩
  · exact Prod.ext (show ℓ w.val = 0 from (show w.val ∈ LinearMap.ker ℓ by rw [hk]; exact w.property))
      (hp w)
  · rw [rootsOfUnity.smul_eq_mul, hχ]
    exact Prod.ext (hl g z) (hp' g z)

namespace ReflectionCoordinates

variable {ρ D} (B : ReflectionCoordinates ρ D)

omit [Finite H] in
/-- The model projection raises only the normal coordinate to the stabilizer order. -/
@[expose] noncomputable def powerMap (z : E) : ℂ × D :=
  ((B.e z).1 ^ r, (B.e z).2)

omit [Finite H] in
theorem continuous_powerMap : Continuous B.powerMap :=
  (B.e.continuous.fst.pow _).prodMk B.e.continuous.snd

theorem isOpenMap_powerMap : IsOpenMap B.powerMap := by
  let : NeZero r := ⟨Nat.card_pos.ne'⟩
  exact ((Complex.isOpenQuotientMap_pow r).isOpenMap.prodMap (Homeomorph.refl D).isOpenMap).comp B.e.isOpenMap

@[simp] theorem powerMap_subtype (w : D) : B.powerMap w.val = (0, w) := by
  rw [powerMap, B.map_subtype]
  exact Prod.ext (zero_pow Nat.card_pos.ne') rfl

/-- Two transverse points project to the same point precisely when they differ
by an element fixing the whole hyperplane pointwise. -/
theorem powerMap_eq_iff (x y : E) :
    B.powerMap x = B.powerMap y ↔ ∃ g : K, ρ g.val x = y := by
  rw [powerMap, powerMap, Prod.mk.injEq,
    TauCeti.pow_eq_pow_iff_exists_rootsOfUnity_smul Nat.card_pos.ne']
  constructor
  · rintro ⟨⟨ζ, hζ⟩, h⟩
    obtain ⟨g, rfl⟩ := B.χ.surjective ζ
    refine ⟨g, B.e.injective ?_⟩
    rw [B.map_action]
    exact Prod.ext hζ h
  · rintro ⟨g, rfl⟩
    rw [B.map_action]
    exact ⟨⟨B.χ g, rfl⟩, rfl⟩

/-- The model projection induces a homeomorphism onto an open set on the
orbit space of every invariant open slice. -/
theorem exists_quotient_homeomorph [MulAction K E] (hact : ∀ (g : K) (z : E), g • z = ρ g.val z)
    (U : SubMulAction K E) (hu : IsOpen (U : Set E)) :
    IsOpen (B.powerMap '' (U : Set E)) ∧
    ∃ e : orbitRel.Quotient K U ≃ₜ B.powerMap '' (U : Set E),
      ∀ z : U, (e (Quotient.mk (orbitRel K U) z) : ℂ × D) = B.powerMap z.val := by
  let f : C(U, B.powerMap '' (U : Set E)) :=
    ⟨imageFactorization B.powerMap (U : Set E),
      (B.continuous_powerMap.comp continuous_subtype_val).subtype_mk _⟩
  have hf : Topology.IsQuotientMap f := by
    apply IsOpenMap.isQuotientMap _ f.continuous imageFactorization_surjective
    exact (B.isOpenMap_powerMap.comp hu.isOpenMap_subtype_val).codRestrict _
  have he (x y : U) : orbitRel K U x y ↔ Setoid.ker f x y := by
    rw [orbitRel_apply, SubMulAction.mem_orbit_subMul_iff, mem_orbit_iff, Setoid.ker_def,
      ← Subtype.coe_inj, eq_comm]
    change (∃ g : K, g • y.val = x.val) ↔ B.powerMap y.val = B.powerMap x.val
    simp only [hact, B.powerMap_eq_iff]
  exact ⟨B.isOpenMap_powerMap _ hu,
    (Homeomorph.Quotient.congrRight he).trans hf.homeomorph, fun _ ↦ rfl⟩

end ReflectionCoordinates
end LeanGeometry
