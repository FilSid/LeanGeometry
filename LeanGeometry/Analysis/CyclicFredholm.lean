module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Involution
public import LeanGeometry.Analysis.CyclicCliffordArrays

/-! # A cyclic obstruction from the Fredholm index

We compare the indices on each eigenspace of a weighted cyclic action.
A trivial kernel representation and surjectivity turn the indices into
multiplicities of the weights. The alternating sum of their traces on the
exterior algebra cannot vanish at a nontrivial scalar.
-/

public section
namespace LeanGeometry.CyclicFredholm

open ContinuousLinearMap Module Module.End CyclicClifford

noncomputable section

section Lift

variable {W H : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T : W →L[ℂ] H} {U : W →L[ℂ] W} {V : H →L[ℂ] H} {p : ℕ}

/-- A periodic operator cannot act by a nontrivial translation along a fixed vector. -/
private theorem fixed_of_fixed_sub (hp : 0 < p) (hU : U ^ p = 1)
    (x : W) (h : U (U x - x) = U x - x) : U x = x := by
  have hpow (n : ℕ) : (U ^ n) x = x + (n : ℂ) • (U x - x) := by
    induction n with
    | zero => rw [pow_zero, one_apply_eq_self, Nat.cast_zero, zero_smul, add_zero]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_smul, h, Nat.cast_succ, add_smul, one_smul]
      abel
  have he := hpow p
  rw [hU, one_apply_eq_self, eq_comm, add_eq_left] at he
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hp.ne'))

/-- Lift an eigenvector through a surjection with fixed kernel. The defect of an
arbitrary lift is fixed, so off the fixed space it can be canceled explicitly. -/
private theorem exists_lift (hp : 0 < p) (hT : Function.Surjective T)
    (hU : U ^ p = 1) (hTU : T.comp U = V.comp T) (hfix : ∀ x, T x = 0 → U x = x)
    {ν : ℂ} (y : H) (hy : V y = ν • y) :
    ∃ x, T x = y ∧ U x = ν • x := by
  obtain ⟨x, hx⟩ := hT y
  have hzero : T (U x - ν • x) = 0 := by
    rw [map_sub, map_smul, show T (U x) = V (T x) from DFunLike.congr_fun hTU x, hx, hy,
      sub_self]
  have h := hfix _ hzero
  by_cases hν : ν = 1
  · rw [hν, one_smul] at h
    exact ⟨x, hx, by rw [hν, one_smul, fixed_of_fixed_sub hp hU x h]⟩
  let z := (1 - ν)⁻¹ • (U x - ν • x)
  have hz : (1 - ν) • z = U x - ν • x := smul_inv_smul₀ (sub_ne_zero.mpr (Ne.symm hν)) _
  rw [sub_smul, one_smul] at hz
  have hUz : U z = z := by simp only [z, map_smul, h]
  have hTz : T z = 0 := by simp only [z, map_smul, hzero, smul_zero]
  refine ⟨x - z, by rw [map_sub, hTz, sub_zero, hx], ?_⟩
  rw [map_sub, hUz, smul_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mp hz.symm

end Lift

section Comparison

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- An intertwining isomorphism induces isomorphisms on all eigenspaces. -/
private def onEigenspace (e : E ≃L[ℂ] F) {U : E →L[ℂ] E} {V : F →L[ℂ] F}
    (he : e.toContinuousLinearMap.comp U = V.comp e.toContinuousLinearMap) (μ : ℂ) :
    eigenspace U.toLinearMap μ ≃L[ℂ] eigenspace V.toLinearMap μ := by
  have hi : e.symm.toContinuousLinearMap.comp V = U.comp e.symm.toContinuousLinearMap := by
    ext x
    apply e.injective
    have he' : e (U (e.symm x)) = V (e (e.symm x)) := DFunLike.congr_fun he (e.symm x)
    change e (e.symm (V x)) = e (U (e.symm x))
    rw [he', e.apply_symm_apply, e.apply_symm_apply]
  refine ContinuousLinearEquiv.equivOfInverse
    (e.toContinuousLinearMap.restrictEigenspace he μ)
    (e.symm.toContinuousLinearMap.restrictEigenspace hi μ) ?_ ?_
  · intro x
    apply Subtype.ext
    rw [coe_restrictEigenspace_apply, coe_restrictEigenspace_apply]
    exact e.symm_apply_apply x.val
  · intro x
    apply Subtype.ext
    rw [coe_restrictEigenspace_apply, coe_restrictEigenspace_apply]
    exact e.apply_symm_apply x.val

private theorem coe_onEigenspace (e : E ≃L[ℂ] F) {U : E →L[ℂ] E} {V : F →L[ℂ] F}
    (he : e.toContinuousLinearMap.comp U = V.comp e.toContinuousLinearMap) (μ : ℂ)
    (x : eigenspace U.toLinearMap μ) : (onEigenspace e he μ x : F) = e x :=
  coe_restrictEigenspace_apply e.toContinuousLinearMap he μ x

private theorem compact_of_subtype_comp {P : Submodule ℂ F} (hc : IsClosed (P : Set F))
    (A : E →L[ℂ] P) (h : IsCompactOperator (P.subtypeL.comp A)) : IsCompactOperator A :=
  h.codRestrict (fun x ↦ (A x).property) hc

/-- Compare the two restrictions by moving the isomorphisms to the ends
of the diagram and applying compact stability there. -/
private theorem index_eq [CompleteSpace E] [CompleteSpace H]
    (T : E →L[ℂ] F) (S : G →L[ℂ] H) (e : E ≃L[ℂ] G) (f : F ≃L[ℂ] H)
    {U : E →L[ℂ] E} {V : F →L[ℂ] F} {U' : G →L[ℂ] G} {V' : H →L[ℂ] H}
    (hT : T.comp U = V.comp T) (hS : S.comp U' = V'.comp S)
    (he : e.toContinuousLinearMap.comp U = U'.comp e.toContinuousLinearMap)
    (hf : f.toContinuousLinearMap.comp V = V'.comp f.toContinuousLinearMap)
    (hK : IsCompactOperator (S.comp e.toContinuousLinearMap - f.toContinuousLinearMap.comp T))
    (μ : ℂ) (hFred : (T.restrictEigenspace hT μ).IsFredholm) :
    (S.restrictEigenspace hS μ).index = (T.restrictEigenspace hT μ).index := by
  let : CompleteSpace (eigenspace U.toLinearMap μ) := (U.isClosed_eigenspace μ).completeSpace_coe
  let : CompleteSpace (eigenspace V'.toLinearMap μ) :=
    (V'.isClosed_eigenspace μ).completeSpace_coe
  let A := (onEigenspace f hf μ).toContinuousLinearMap.comp (T.restrictEigenspace hT μ)
  let B := (S.restrictEigenspace hS μ).comp (onEigenspace e he μ).toContinuousLinearMap
  have hAB : IsCompactOperator (B - A) := by
    apply compact_of_subtype_comp (V'.isClosed_eigenspace μ)
    have eq : (eigenspace V'.toLinearMap μ).subtypeL.comp (B - A) =
        (S.comp e.toContinuousLinearMap - f.toContinuousLinearMap.comp T).comp
          (eigenspace U.toLinearMap μ).subtypeL := by
      ext x
      simp only [A, B, comp_apply, sub_apply, Submodule.subtypeL_apply,
        Submodule.coe_sub, ContinuousLinearEquiv.coe_coe, coe_restrictEigenspace_apply,
        coe_onEigenspace]
    rw [eq]
    exact hK.comp_clm (eigenspace U.toLinearMap μ).subtypeL
  have hi := index_add_of_isCompactOperator (hFred.equiv_comp (onEigenspace f hf μ)) hAB
  change (A + (B - A)).index = A.index at hi
  rw [add_sub_cancel, show B.index = _ from
      index_comp_equiv (S.restrictEigenspace hS μ) (onEigenspace e he μ),
    show A.index = _ from index_equiv_comp (T.restrictEigenspace hT μ) (onEigenspace f hf μ)] at hi
  exact hi

end Comparison

section Array

variable {W H ι : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T : W →L[ℂ] H} {U : W →L[ℂ] W} {V : H →L[ℂ] H} {p : ℕ}
  (χ : ℂˣ) (d : ι → ℕ) (hTU : T.comp U = V.comp T) (μ : ℂ)

private theorem array_intertwines (h : T.comp U = V.comp T) :
    (arrayMap T ι).comp (weightedAction χ U ι d) =
      (weightedAction χ V ι d).comp (arrayMap T ι) := by
  ext x i
  simp only [comp_apply, arrayMap_apply, weightedAction_apply, map_smul]
  exact congrArg (((↑(χ⁻¹) : ℂ) ^ d i) • ·) (DFunLike.congr_fun h (x i))

private abbrev block (h : T.comp U = V.comp T) (a : ℂ) :=
  (arrayMap T ι).restrictEigenspace (array_intertwines χ d h) a

private theorem block_apply (x : eigenspace (weightedAction χ U ι d).toLinearMap μ) (i : ι) :
    (block χ d hTU μ x).val i = T (x.val i) := by
  rw [block, coe_restrictEigenspace_apply, arrayMap_apply]

private theorem mem_weighted_iff (x : ι → W) :
    x ∈ eigenspace (weightedAction χ U ι d).toLinearMap μ ↔
      ∀ i, (↑(χ⁻¹) : ℂ) ^ d i • U (x i) = μ • x i := by
  rw [mem_eigenspace_iff, funext_iff]
  simp only [ContinuousLinearMap.coe_coe, weightedAction_apply, Pi.smul_apply]

include hTU in
private theorem block_surjective (hp : 0 < p) (hT : Function.Surjective T)
    (hU : U ^ p = 1) (hfix : ∀ x, T x = 0 → U x = x) :
    Function.Surjective (block χ d hTU μ) := by
  intro y
  have hcoord (i : ι) : ∃ x, T x = y.val i ∧ (↑(χ⁻¹) : ℂ) ^ d i • U x = μ • x := by
    let a := (↑(χ⁻¹) : ℂ) ^ d i
    have ha : a ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
    have hy : a • V (y.val i) = μ • y.val i :=
      (mem_weighted_iff χ d μ y.val).mp y.property i
    have hy' : V (y.val i) = (a⁻¹ * μ) • y.val i := by
      rw [mul_smul, ← hy, inv_smul_smul₀ ha]
    obtain ⟨x, hx, hx'⟩ := exists_lift hp hT hU hTU hfix _ hy'
    exact ⟨x, hx, by rw [hx', mul_smul, smul_inv_smul₀ ha]⟩
  choose x hx hx' using hcoord
  refine ⟨⟨x, (mem_weighted_iff χ d μ x).mpr hx'⟩, Subtype.ext ?_⟩
  funext i
  rw [block_apply]
  exact hx i

private theorem mem_ker_block (x : eigenspace (weightedAction χ U ι d).toLinearMap μ) :
    x ∈ (block χ d hTU μ).ker ↔ ∀ i, T (x.val i) = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Subtype.ext_iff, funext_iff]
  simp only [block_apply, Submodule.coe_zero, Pi.zero_apply]

/-- Only coordinates of weight `μ` contribute to the kernel. -/
private def kerEquiv (hfix : ∀ x, T x = 0 → U x = x) :
    (block χ d hTU μ).ker ≃ₗ[ℂ] ({i // (↑(χ⁻¹) : ℂ) ^ d i = μ} → T.ker) := by
  classical
  let P (i : ι) := (↑(χ⁻¹) : ℂ) ^ d i = μ
  let r : (block χ d hTU μ).ker →ₗ[ℂ] ({i // P i} → T.ker) :=
    { toFun := fun x i ↦ ⟨x.val.val i.val, (mem_ker_block χ d hTU μ _).mp x.property i.val⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine LinearEquiv.ofBijective r ⟨?_, ?_⟩
  · intro x y hxy
    have hzero (z : (block χ d hTU μ).ker) (i : ι) (hi : ¬ P i) : z.val.val i = 0 := by
      have hz := (mem_weighted_iff χ d μ z.val.val).mp z.val.property i
      rw [hfix _ ((mem_ker_block χ d hTU μ _).mp z.property i)] at hz
      by_contra hn
      exact hi ((smul_left_inj hn).mp hz)
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : P i
    · exact congrArg Subtype.val (congrFun hxy ⟨i, hi⟩)
    · rw [hzero x i hi, hzero y i hi]
  · intro f
    let a (i : ι) : T.ker := if h : P i then f ⟨i, h⟩ else 0
    have ha (i : ι) : T (a i).val = 0 := (a i).property
    have he : (fun i ↦ (a i).val) ∈ eigenspace (weightedAction χ U ι d).toLinearMap μ := by
      apply (mem_weighted_iff χ d μ _).mpr
      intro i
      rw [hfix _ (ha i)]
      by_cases hi : (↑(χ⁻¹) : ℂ) ^ d i = μ
      · rw [hi]
      · have hz : a i = 0 := dite_eq_right hi
        rw [hz, Submodule.coe_zero, smul_zero, smul_zero]
    refine ⟨⟨⟨_, he⟩, (mem_ker_block χ d hTU μ _).mpr ha⟩, ?_⟩
    funext i
    change a i.val = f i
    exact dite_eq_left i.property

private theorem block_index [Fintype ι] [CompleteSpace W] [CompleteSpace H]
    (hp : 0 < p) (hT : Function.Surjective T) (hU : U ^ p = 1)
    (hker : finrank ℂ T.ker = 1) (hfix : ∀ x, T x = 0 → U x = x) :
    (block χ d hTU μ).IsFredholm ∧
      (block χ d hTU μ).index = (Fintype.card {i // (↑(χ⁻¹) : ℂ) ^ d i = μ} : ℤ) := by
  have : Module.Finite ℂ T.ker := finite_of_finrank_eq_succ hker
  let e := kerEquiv χ d hTU μ hfix
  have hs := block_surjective χ d hTU μ hp hT hU hfix
  constructor
  · let : CompleteSpace (eigenspace (weightedAction χ U ι d).toLinearMap μ) :=
      ((weightedAction χ U ι d).isClosed_eigenspace μ).completeSpace_coe
    let : CompleteSpace (eigenspace (weightedAction χ V ι d).toLinearMap μ) :=
      ((weightedAction χ V ι d).isClosed_eigenspace μ).completeSpace_coe
    apply IsFredholm.of_finite_ker_coker
    · exact Module.Finite.of_injective e.toLinearMap e.injective
    · rw [LinearMap.range_eq_top.mpr hs]
      infer_instance
  · rw [index_of_surjective _ hs, e.finrank_eq, finrank_pi_fintype]
    simp only [hker, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

end Array

section Character

open Finset

/-- Group the sum of the weights by their values. -/
private theorem sum_weights {ι : Type*} [Fintype ι] (f : ι → ℂ) (s : Finset ℂ)
    (hs : ∀ i ∈ univ, f i ∈ s) :
    ∑ i, f i = ∑ μ ∈ s, Fintype.card {i // f i = μ} • μ := by
  rw [← sum_fiberwise_of_maps_to hs f]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [Fintype.card_subtype, ← sum_const]
  exact sum_congr rfl fun i hi ↦ (mem_filter.mp hi).2

/-- Evaluate the alternating character using the product expansion over subsets. -/
private theorem alternating_sum (k : ℕ) (z : ℂ) :
    (∑ i : EvenMask k, z ^ i.val.card) - (∑ i : OddMask k, z ^ i.val.card) = (1 - z) ^ k := by
  have hp := prod_one_add (f := fun _ : Fin k ↦ -z) univ
  simp only [prod_const, card_univ, Fintype.card_fin, powerset_univ] at hp
  rw [sub_eq_add_neg, sub_eq_add_neg, hp,
    ← Fintype.sum_subtype_add_sum_subtype (fun i : Finset (Fin k) ↦ Even i.card),
    ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun i _ ↦ (i.property.neg_pow z).symm
  · refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun i ↦ Nat.not_even_iff_odd.symm))
      _ _ fun i ↦ ?_
    exact (i.property.neg_pow z).symm

private theorem exists_card_ne (k : ℕ) {z : ℂ} (hz : z ≠ 1) :
    ∃ μ : ℂ, Fintype.card {i : EvenMask k // z ^ i.val.card = μ} ≠
      Fintype.card {i : OddMask k // z ^ i.val.card = μ} := by
  let a := fun i : EvenMask k ↦ z ^ i.val.card
  let b := fun i : OddMask k ↦ z ^ i.val.card
  let s := univ.image a ∪ univ.image b
  have ha : ∀ i ∈ univ, a i ∈ s := fun i hi ↦ mem_union_left _ (mem_image_of_mem a hi)
  have hb : ∀ i ∈ univ, b i ∈ s := fun i hi ↦ mem_union_right _ (mem_image_of_mem b hi)
  by_contra! h
  have hsum : ∑ i, a i = ∑ i, b i := by
    rw [sum_weights a s ha, sum_weights b s hb]
    exact sum_congr rfl fun μ _ ↦ congrArg (· • μ) (h μ)
  exact pow_ne_zero k (sub_ne_zero.mpr hz.symm)
    ((alternating_sum k z).symm.trans (sub_eq_zero.mpr hsum))

end Character

variable {W H : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace W] [CompleteSpace H]
  {p k : ℕ} {χ : ℂˣ}

/-- A surjective operator with one-dimensional fixed kernel cannot admit
equivariant isomorphisms of its even and odd arrays commuting with it modulo
compact operators for a nontrivial weight. Only the domain action needs a
period bound. -/
theorem false_of_array_equivs (hp : 0 < p) (hχ : χ ≠ 1)
    (T : W →L[ℂ] H) (U : W →L[ℂ] W) (V : H →L[ℂ] H)
    (hT : Function.Surjective T) (hU : U ^ p = 1) (hTU : T.comp U = V.comp T)
    (hker : finrank ℂ T.ker = 1) (hfix : ∀ x, T x = 0 → U x = x)
    (e : (EvenMask k → W) ≃L[ℂ] (OddMask k → W))
    (f : (EvenMask k → H) ≃L[ℂ] (OddMask k → H))
    (he : e.toContinuousLinearMap.comp (weightedAction χ U (EvenMask k) (fun i ↦ i.val.card)) =
      (weightedAction χ U (OddMask k) (fun i ↦ i.val.card)).comp e.toContinuousLinearMap)
    (hf : f.toContinuousLinearMap.comp (weightedAction χ V (EvenMask k) (fun i ↦ i.val.card)) =
      (weightedAction χ V (OddMask k) (fun i ↦ i.val.card)).comp f.toContinuousLinearMap)
    (hK : IsCompactOperator ((arrayMap T (OddMask k)).comp e.toContinuousLinearMap -
      f.toContinuousLinearMap.comp (arrayMap T (EvenMask k)))) : False := by
  have hz : (↑(χ⁻¹) : ℂ) ≠ 1 := fun h ↦ hχ (inv_eq_one.mp (Units.val_eq_one.mp h))
  obtain ⟨μ, hμ⟩ := exists_card_ne k hz
  let a := fun i : EvenMask k ↦ i.val.card
  let b := fun i : OddMask k ↦ i.val.card
  obtain ⟨hFred, hi⟩ := block_index χ a hTU μ hp hT hU hker hfix
  have hj := (block_index χ b hTU μ hp hT hU hker hfix).2
  have eq := index_eq (arrayMap T (EvenMask k)) (arrayMap T (OddMask k)) e f
    (array_intertwines χ a hTU) (array_intertwines χ b hTU) he hf hK μ hFred
  exact hμ (Int.ofNat_inj.mp (hi.symm.trans (eq.symm.trans hj)))

end

end LeanGeometry.CyclicFredholm
