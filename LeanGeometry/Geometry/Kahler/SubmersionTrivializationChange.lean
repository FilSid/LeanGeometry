module

public import LeanGeometry.Geometry.Kahler.RicciDensity
public import Mathlib.Geometry.Manifold.Diffeomorph

/-! # Changing the base coordinates of a trivialization

A change of base coordinates acts on the base factor of a trivialization.
A complex linear change also preserves the zero fiber and permits that fiber
to retain its given complex structure and positive form.
-/

public section

namespace LeanGeometry.Kahler

open Function KAWA
open scoped ContDiff Manifold

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E E' F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {H H' K L : Type*} [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace K] [TopologicalSpace L]
    {IB : ModelWithCorners 𝕜 E H} {IB' : ModelWithCorners 𝕜 E' H'}
    {IN : ModelWithCorners 𝕜 F K} {IX : ModelWithCorners 𝕜 G L}
    {B B' N X : Type*} [TopologicalSpace B] [ChartedSpace H B]
    [TopologicalSpace B'] [ChartedSpace H' B'] [TopologicalSpace N] [ChartedSpace K N]
    [TopologicalSpace X] [ChartedSpace L X] {k : ℕ∞ω}

/-- Reparametrize a trivialization along a diffeomorphism of the base. Its restriction
to every fiber is preserved under the corresponding change of base point. -/
theorem exists_relabelled_trivialization (Z : X → B) (A : B ≃ₘ^k⟮IB, IB'⟯ B')
    (T : B × N ≃ₜ X) (hbase : ∀ y x, Z (T (y, x)) = y)
    (hT : ContMDiff (IB.prod IN) IX k T) (hTi : ContMDiff IX (IB.prod IN) k T.symm) :
    ∃ T' : B' × N ≃ₜ X, (∀ y x, (A ∘ Z) (T' (y, x)) = y) ∧
      (∀ y x, T' (A y, x) = T (y, x)) ∧
      ContMDiff (IB'.prod IN) IX k T' ∧ ContMDiff IX (IB'.prod IN) k T'.symm := by
  let D : (B × N) ≃ₘ^k⟮IB.prod IN, IX⟯ X := ⟨T.toEquiv, hT, hTi⟩
  let D' := (A.symm.prodCongr (Diffeomorph.refl IN N k)).trans D
  refine ⟨D'.toHomeomorph, ?_, ?_, D'.contMDiff, D'.symm.contMDiff⟩
  · intro y x
    change A (Z (T (A.symm y, x))) = y
    rw [hbase, A.apply_symm_apply]
  · intro y x
    change T (A.symm (A y), x) = T (y, x)
    rw [A.symm_apply_apply]

end

local notation "V(" j ")" => (Fin j → ℂ)
local notation "N(" Z ")" => {x // Z x = 0}
local notation "I(" j ")" => 𝓘(ℂ, V(j))

/-- A complex linear change of the base labels preserves a holomorphic trivialization
normalized to be the inclusion at the zero fiber. -/
theorem exists_trivialization_of_linear_equiv {n d r : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace V(n) X] (Z : X → V(d)) (A : V(d) ≃L[ℂ] V(d))
    (ht : ∃ (_ : CompactSpace N(Z)) (_ : ConnectedSpace N(Z))
      (_ : ChartedSpace V(r) N(Z)) (_ : IsManifold I(r) ω N(Z))
      (b : ↥(closedForms r N(Z))) (_ : IsPositiveForm b)
      (_ : V(n) ≃L[ℂ] (V(d) × V(r))) (T : V(d) × N(Z) ≃ₜ X),
      (∀ y x, Z (T (y, x)) = y) ∧ (∀ x, T (0, x) = x.val) ∧
      ContMDiff (I(d).prod I(r)) I(n) ω T ∧ ContMDiff I(n) (I(d).prod I(r)) ω T.symm) :
    ∃ (_ : CompactSpace N(A ∘ Z)) (_ : ConnectedSpace N(A ∘ Z))
      (_ : ChartedSpace V(r) N(A ∘ Z)) (_ : IsManifold I(r) ω N(A ∘ Z))
      (b : ↥(closedForms r N(A ∘ Z))) (_ : IsPositiveForm b)
      (_ : V(n) ≃L[ℂ] (V(d) × V(r))) (T : V(d) × N(A ∘ Z) ≃ₜ X),
      (∀ y x, (A ∘ Z) (T (y, x)) = y) ∧ (∀ x, T (0, x) = x.val) ∧
      ContMDiff (I(d).prod I(r)) I(n) ω T ∧ ContMDiff I(n) (I(d).prod I(r)) ω T.symm := by
  have hzero : (fun x : X ↦ (A ∘ Z) x = 0) = (fun x : X ↦ Z x = 0) := by
    funext x
    exact propext (map_eq_zero_iff A A.injective)
  rw [hzero]
  obtain ⟨hc, hconn, hs, hm, b, hb, P, T, hbase, hinc, hT, hTi⟩ := ht
  let D : V(d) ≃ₘ^ω⟮I(d), I(d)⟯ V(d) :=
    ⟨A.toEquiv, A.toContinuousLinearMap.contMDiff, A.symm.toContinuousLinearMap.contMDiff⟩
  obtain ⟨T', hbase', hchange, hT', hTi'⟩ := exists_relabelled_trivialization Z D T hbase hT hTi
  refine ⟨hc, hconn, hs, hm, b, hb, P, T', hbase', fun x ↦ ?_, hT', hTi'⟩
  have h := hchange 0 x
  change T' (A 0, x) = T (0, x) at h
  simpa only [map_zero, hinc] using h

end LeanGeometry.Kahler
