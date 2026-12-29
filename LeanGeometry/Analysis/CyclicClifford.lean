module

public import LeanGeometry.Analysis.CyclicCliffordArrays
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # Clifford multiplication on even and odd arrays

The two coefficient families act by exterior and interior multiplication on the corresponding
mask coordinates. The sign records the indices below the toggled index. Terms in the square
with distinct indices cancel, and the diagonal terms sum to the identity.
-/

public section
namespace LeanGeometry.CyclicClifford

open scoped BigOperators

noncomputable section

private def toggle {k : ℕ} (i : Fin k) (s : Finset (Fin k)) : Finset (Fin k) :=
  if i ∈ s then s.erase i else insert i s

private theorem mem_toggle_same {k : ℕ} (i : Fin k) (s : Finset (Fin k)) :
    i ∈ toggle i s ↔ i ∉ s := by
  by_cases h : i ∈ s <;> simp [toggle, h]

private theorem mem_toggle_of_ne {k : ℕ} {i j : Fin k} (hij : j ≠ i) (s : Finset (Fin k)) :
    j ∈ toggle i s ↔ j ∈ s := by
  by_cases h : i ∈ s <;> simp [toggle, h, hij]

private theorem toggle_toggle {k : ℕ} (i : Fin k) (s : Finset (Fin k)) :
    toggle i (toggle i s) = s := by
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp only [mem_toggle_same, not_not]
  · simp only [mem_toggle_of_ne h]

private theorem toggle_comm {k : ℕ} {i j : Fin k} (hij : i ≠ j) (s : Finset (Fin k)) :
    toggle j (toggle i s) = toggle i (toggle j s) := by
  ext a
  rcases eq_or_ne a i with rfl | hai
  · simp only [mem_toggle_of_ne hij, mem_toggle_same]
  · rcases eq_or_ne a j with rfl | haj
    · simp only [mem_toggle_of_ne hai, mem_toggle_same]
    · simp only [mem_toggle_of_ne hai, mem_toggle_of_ne haj]

private theorem card_toggle_of_mem {k : ℕ} {i : Fin k} {s : Finset (Fin k)} (h : i ∈ s) :
    (toggle i s).card + 1 = s.card := by
  simpa only [toggle, ite_eq_left h] using Finset.card_erase_add_one h

private theorem card_toggle_of_notMem {k : ℕ} {i : Fin k} {s : Finset (Fin k)} (h : i ∉ s) :
    (toggle i s).card = s.card + 1 := by
  simpa only [toggle, ite_eq_right h] using Finset.card_insert_of_notMem h

private theorem odd_card_toggle_of_even {k : ℕ} (i : Fin k) {s : Finset (Fin k)}
    (h : Even s.card) : Odd (toggle i s).card := by
  by_cases hi : i ∈ s
  · rw [← card_toggle_of_mem hi, Nat.even_add'] at h
    exact h.mpr odd_one
  · exact (card_toggle_of_notMem hi).symm ▸ h.add_one

private theorem even_card_toggle_of_odd {k : ℕ} (i : Fin k) {s : Finset (Fin k)}
    (h : Odd s.card) : Even (toggle i s).card := by
  by_cases hi : i ∈ s
  · rw [← card_toggle_of_mem hi, Nat.odd_add'] at h
    exact h.mp odd_one
  · exact (card_toggle_of_notMem hi).symm ▸ h.add_one

private def maskSign {k : ℕ} (i : Fin k) (s : Finset (Fin k)) : ℂ :=
  (-1) ^ (s.filter (· < i)).card

private theorem filter_lt_toggle {k : ℕ} (i j : Fin k) (s : Finset (Fin k)) :
    (toggle j s).filter (· < i) =
      if j < i then toggle j (s.filter (· < i)) else s.filter (· < i) := by
  by_cases hlt : j < i <;> by_cases hmem : j ∈ s <;>
    simp [toggle, hlt, hmem, Finset.filter_erase, Finset.filter_insert]

private theorem maskSign_toggle {k : ℕ} (i j : Fin k) (s : Finset (Fin k)) :
    maskSign i (toggle j s) = if j < i then -maskSign i s else maskSign i s := by
  simp only [maskSign, filter_lt_toggle]
  by_cases hlt : j < i
  · rw [ite_eq_left hlt, ite_eq_left hlt]
    by_cases hm : j ∈ s.filter (· < i)
    · rw [← card_toggle_of_mem hm, pow_succ, mul_neg_one, neg_neg]
    · rw [card_toggle_of_notMem hm, pow_succ, mul_neg_one]
  · rw [ite_eq_right hlt, ite_eq_right hlt]

private theorem maskSign_toggle_same {k : ℕ} (i : Fin k) (s : Finset (Fin k)) :
    maskSign i (toggle i s) = maskSign i s := by
  simp only [maskSign_toggle, lt_irrefl, ite_false]

private theorem maskSign_mul_self {k : ℕ} (i : Fin k) (s : Finset (Fin k)) :
    maskSign i s * maskSign i s = 1 := by
  rw [maskSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private theorem maskSign_mul_toggle_comm {k : ℕ} {i j : Fin k} (h : i ≠ j) (s : Finset (Fin k)) :
    maskSign i s * maskSign j (toggle i s) = -(maskSign j s * maskSign i (toggle j s)) := by
  rw [maskSign_toggle j i, maskSign_toggle i j]
  rcases lt_or_gt_of_ne h with hij | hji
  · simp only [ite_eq_left hij, ite_eq_right hij.not_gt, mul_neg]
    rw [mul_comm (maskSign i s) (maskSign j s)]
  · simp only [ite_eq_left hji, ite_eq_right hji.not_gt, mul_neg, neg_neg]
    exact mul_comm _ _

private theorem sum_sum_eq_diag_of_add_swap_eq_zero {ι G : Type*} [Fintype ι] [AddCommMonoid G]
    (f : ι → ι → G) (h : ∀ i j, i ≠ j → f i j + f j i = 0) :
    (∑ i, ∑ j, f i j) = ∑ i, f i i := by
  classical
  rw [← Fintype.sum_prod_type']
  have hoff :
      ∑ p ∈ (Finset.univ : Finset (ι × ι)).filter (fun p ↦ ¬ p.1 = p.2),
        f p.1 p.2 = 0 := by
    refine Finset.sum_involution (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      exact h p.1 p.2 (Finset.mem_filter.mp hp).2
    · rintro ⟨i, j⟩ hp _ hswap
      exact (Finset.mem_filter.mp hp).2 (congrArg Prod.snd hswap)
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he ↦ (Finset.mem_filter.mp hp).2 he.symm⟩
    · intro p hp
      exact Prod.swap_swap p
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : ι × ι ↦ p.1 = p.2),
    hoff, add_zero, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def coefficient (A B : Fin k → E →L[ℂ] E) (i : Fin k) (s : Finset (Fin k)) :
    E →L[ℂ] E :=
  if i ∈ s then A i else B i

private theorem coefficient_toggle_of_ne (A B : Fin k → E →L[ℂ] E) {i j : Fin k}
    (h : i ≠ j) (s : Finset (Fin k)) :
    coefficient A B i (toggle j s) = coefficient A B i s := by
  simp only [coefficient, mem_toggle_of_ne h]

private theorem coefficient_comp_coefficient_toggle_same (A B : Fin k → E →L[ℂ] E)
    (hAB : ∀ i j, Commute (A i) (B j)) (i : Fin k) (s : Finset (Fin k)) :
    (coefficient A B i s).comp (coefficient A B i (toggle i s)) = (A i).comp (B i) := by
  simp only [coefficient, mem_toggle_same]
  by_cases h : i ∈ s
  · simp only [ite_eq_left h, ite_eq_right (not_not_intro h)]
  · simp only [ite_eq_right h, ite_eq_left h]
    exact (hAB i i).symm.eq

private theorem coefficient_commute (A B : Fin k → E →L[ℂ] E)
    (hAA : ∀ i j, Commute (A i) (A j)) (hBB : ∀ i j, Commute (B i) (B j))
    (hAB : ∀ i j, Commute (A i) (B j)) (i j : Fin k) (s : Finset (Fin k)) :
    Commute (coefficient A B i s) (coefficient A B j s) := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp only [coefficient, hi, hj, ite_true, ite_false]
  · exact hAA i j
  · exact hAB i j
  · exact (hAB j i).symm
  · exact hBB i j

private def cliffordMap (A B : Fin k → E →L[ℂ] E)
    {P Q : Finset (Fin k) → Prop} (hQP : ∀ i s, Q s → P (toggle i s)) :
    ({s // P s} → E) →L[ℂ] ({s // Q s} → E) :=
  ContinuousLinearMap.pi fun s ↦ ∑ i, maskSign i s.val •
    (coefficient A B i s.val).comp (ContinuousLinearMap.proj ⟨toggle i s.val, hQP i s.val s.prop⟩)

private theorem cliffordMap_apply (A B : Fin k → E →L[ℂ] E)
    {P Q : Finset (Fin k) → Prop} (hQP : ∀ i s, Q s → P (toggle i s))
    (u : {s // P s} → E) (s : {s // Q s}) :
    cliffordMap A B hQP u s = ∑ i, maskSign i s.val •
      coefficient A B i s.val (u ⟨toggle i s.val, hQP i s.val s.prop⟩) := by
  simp only [cliffordMap, ContinuousLinearMap.pi_apply, sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

private theorem cliffordMap_comp (A B : Fin k → E →L[ℂ] E)
    (hAA : ∀ i j, Commute (A i) (A j)) (hBB : ∀ i j, Commute (B i) (B j))
    (hAB : ∀ i j, Commute (A i) (B j)) (hsum : ∑ i, (A i).comp (B i) = 1)
    {P Q : Finset (Fin k) → Prop} (hPQ : ∀ i s, P s → Q (toggle i s))
    (hQP : ∀ i s, Q s → P (toggle i s)) :
    (cliffordMap A B hPQ).comp (cliffordMap A B hQP) = .id ℂ ({s // P s} → E) := by
  apply ContinuousLinearMap.ext
  intro u
  funext s
  simp only [ContinuousLinearMap.comp_apply, cliffordMap_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul, ContinuousLinearMap.id_apply]
  let t (i j : Fin k) : {s // P s} :=
    ⟨toggle j (toggle i s.val), hQP j _ (hPQ i s.val s.prop)⟩
  let f (i j : Fin k) : E :=
    (maskSign i s.val * maskSign j (toggle i s.val)) •
      ((coefficient A B i s.val).comp (coefficient A B j (toggle i s.val))) (u (t i j))
  change (∑ i, ∑ j, f i j) = u s
  rw [sum_sum_eq_diag_of_add_swap_eq_zero f]
  · have hdiag (i : Fin k) : f i i = (A i).comp (B i) (u s) := by
      have ht : t i i = s := Subtype.ext (toggle_toggle i s.val)
      dsimp only [f]
      rw [maskSign_toggle_same, maskSign_mul_self, one_smul, ht,
        coefficient_comp_coefficient_toggle_same A B hAB]
    simp_rw [hdiag, ← sum_apply, hsum]
    rfl
  · intro i j hij
    have ht : t i j = t j i := Subtype.ext (toggle_comm hij s.val)
    have hc :
        (coefficient A B i s.val).comp (coefficient A B j (toggle i s.val)) =
          (coefficient A B j s.val).comp (coefficient A B i (toggle j s.val)) := by
      rw [coefficient_toggle_of_ne A B hij, coefficient_toggle_of_ne A B hij.symm]
      exact (coefficient_commute A B hAA hBB hAB i j s.val).eq
    dsimp only [f]
    rw [ht, hc, maskSign_mul_toggle_comm hij, neg_smul, neg_add_cancel]

private def evenToOdd (A B : Fin k → E →L[ℂ] E) :
    (EvenMask k → E) →L[ℂ] (OddMask k → E) :=
  cliffordMap A B fun i _ hs ↦ even_card_toggle_of_odd i hs

private def oddToEven (A B : Fin k → E →L[ℂ] E) :
    (OddMask k → E) →L[ℂ] (EvenMask k → E) :=
  cliffordMap A B fun i _ hs ↦ odd_card_toggle_of_even i hs

/-- Clifford multiplication identifies even and odd arrays under the normalization of the
commuting coefficient families. Its inverse is the same multiplication from odd to even. -/
def cliffordEquiv (A B : Fin k → E →L[ℂ] E)
    (hAA : ∀ i j, Commute (A i) (A j)) (hBB : ∀ i j, Commute (B i) (B j))
    (hAB : ∀ i j, Commute (A i) (B j)) (hsum : ∑ i, (A i).comp (B i) = 1) :
    (EvenMask k → E) ≃L[ℂ] (OddMask k → E) :=
  ContinuousLinearEquiv.equivOfInverse' (evenToOdd A B) (oddToEven A B)
    (cliffordMap_comp A B hAA hBB hAB hsum _ _)
    (cliffordMap_comp A B hAA hBB hAB hsum _ _)

private theorem evenToOdd_weightedAction (A B : Fin k → E →L[ℂ] E)
    (χ : ℂˣ) (U : E →L[ℂ] E)
    (hA : ∀ i, U.comp (A i) = (χ : ℂ) • (A i).comp U)
    (hB : ∀ i, U.comp (B i) = (↑(χ⁻¹) : ℂ) • (B i).comp U) :
    (evenToOdd A B).comp (weightedAction χ U (EvenMask k) (fun s ↦ s.val.card)) =
      (weightedAction χ U (OddMask k) (fun s ↦ s.val.card)).comp (evenToOdd A B) := by
  apply ContinuousLinearMap.ext
  intro u
  funext s
  simp only [ContinuousLinearMap.comp_apply, evenToOdd, cliffordMap_apply,
    weightedAction_apply, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul U, smul_comm ((↑(χ⁻¹) : ℂ) ^ s.val.card) (maskSign i s.val)]
  apply congrArg (fun x : E ↦ maskSign i s.val • x)
  let t : EvenMask k := ⟨toggle i s.val, even_card_toggle_of_odd i s.prop⟩
  change coefficient A B i s.val (((↑(χ⁻¹) : ℂ) ^ t.val.card) • U (u t)) =
    ((↑(χ⁻¹) : ℂ) ^ s.val.card) • U (coefficient A B i s.val (u t))
  by_cases hi : i ∈ s.val
  · have hiA : U (A i (u t)) = (χ : ℂ) • A i (U (u t)) :=
      DFunLike.congr_fun (hA i) (u t)
    rw [coefficient, ite_eq_left hi, map_smul, hiA, smul_smul,
      ← card_toggle_of_mem hi, pow_succ, mul_assoc, Units.inv_mul, mul_one]
  · have hiB : U (B i (u t)) = (↑(χ⁻¹) : ℂ) • B i (U (u t)) :=
      DFunLike.congr_fun (hB i) (u t)
    rw [coefficient, ite_eq_right hi, map_smul, hiB, smul_smul,
      show t.val.card = s.val.card + 1 from card_toggle_of_notMem hi, pow_succ]

/-- The even-to-odd Clifford equivalence intertwines the weighted deck actions. -/
theorem cliffordEquiv_intertwines_weightedAction (A B : Fin k → E →L[ℂ] E)
    (hAA : ∀ i j, Commute (A i) (A j)) (hBB : ∀ i j, Commute (B i) (B j))
    (hAB : ∀ i j, Commute (A i) (B j)) (hsum : ∑ i, (A i).comp (B i) = 1)
    (χ : ℂˣ) (U : E →L[ℂ] E)
    (hA : ∀ i, U.comp (A i) = (χ : ℂ) • (A i).comp U)
    (hB : ∀ i, U.comp (B i) = (↑(χ⁻¹) : ℂ) • (B i).comp U) :
    (cliffordEquiv A B hAA hBB hAB hsum).toContinuousLinearMap.comp
        (weightedAction χ U (EvenMask k) (fun s ↦ s.val.card)) =
      (weightedAction χ U (OddMask k) (fun s ↦ s.val.card)).comp
        (cliffordEquiv A B hAA hBB hAB hsum).toContinuousLinearMap := by
  exact evenToOdd_weightedAction A B χ U hA hB

private theorem isCompactOperator_pi {D F ι : Type*} [Finite ι]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (K : ι → D →L[ℂ] F) (hK : ∀ s, IsCompactOperator (K s)) :
    IsCompactOperator (ContinuousLinearMap.pi K) := by
  classical
  let := Fintype.ofFinite ι
  have hsum :
      ContinuousLinearMap.pi K =
        ∑ s, (ContinuousLinearMap.single ℂ (fun _ : ι ↦ F) s).comp (K s) := by
    apply ContinuousLinearMap.ext
    intro x
    funext s
    simp only [ContinuousLinearMap.pi_apply, sum_apply, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
      Finset.sum_pi_single, Finset.mem_univ, ite_true]
  rw [hsum]
  apply (compactOperator (RingHom.id ℂ) D (ι → F)).sum_mem
  intro s _
  exact (hK s).clm_comp (ContinuousLinearMap.single ℂ (fun _ : ι ↦ F) s)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem isCompactOperator_evenToOdd_commutator (T : E →L[ℂ] F)
    (A B : Fin k → E →L[ℂ] E) (A' B' : Fin k → F →L[ℂ] F)
    (hA : ∀ i, IsCompactOperator (T.comp (A i) - (A' i).comp T))
    (hB : ∀ i, IsCompactOperator (T.comp (B i) - (B' i).comp T)) :
    IsCompactOperator ((arrayMap T (OddMask k)).comp (evenToOdd A B) -
      (evenToOdd A' B').comp (arrayMap T (EvenMask k))) := by
  let K (s : OddMask k) (i : Fin k) : (EvenMask k → E) →L[ℂ] F :=
    maskSign i s.val •
      (T.comp (coefficient A B i s.val) - (coefficient A' B' i s.val).comp T).comp
        (ContinuousLinearMap.proj ⟨toggle i s.val, even_card_toggle_of_odd i s.prop⟩)
  have heq :
      (arrayMap T (OddMask k)).comp (evenToOdd A B) -
          (evenToOdd A' B').comp (arrayMap T (EvenMask k)) =
        ContinuousLinearMap.pi (fun s ↦ ∑ i, K s i) := by
    apply ContinuousLinearMap.ext
    intro x
    funext s
    simp only [sub_apply, Pi.sub_apply, ContinuousLinearMap.comp_apply, arrayMap_apply, evenToOdd,
      cliffordMap_apply, ContinuousLinearMap.pi_apply, map_sum, map_smul, sum_apply,
      K, smul_apply, ContinuousLinearMap.proj_apply, smul_sub, Finset.sum_sub_distrib]
  rw [heq]
  apply isCompactOperator_pi _ _
  intro s
  apply (compactOperator (RingHom.id ℂ) (EvenMask k → E) F).sum_mem
  intro i _
  have hc :
      IsCompactOperator (T.comp (coefficient A B i s.val) - (coefficient A' B' i s.val).comp T) := by
    by_cases hi : i ∈ s.val
    · simpa only [coefficient, ite_eq_left hi] using hA i
    · simpa only [coefficient, ite_eq_right hi] using hB i
  let t : EvenMask k := ⟨toggle i s.val, even_card_toggle_of_odd i s.prop⟩
  let P : (EvenMask k → E) →L[ℂ] E := ContinuousLinearMap.proj t
  exact (hc.comp_clm P).smul (maskSign i s.val)

/-- Compact defects of the coefficient intertwiners give a compact defect of the Clifford
intertwiner for the coordinatewise map. -/
theorem isCompactOperator_cliffordEquiv_commutator (T : E →L[ℂ] F)
    (A B : Fin k → E →L[ℂ] E) (A' B' : Fin k → F →L[ℂ] F)
    (hAA : ∀ i j, Commute (A i) (A j)) (hBB : ∀ i j, Commute (B i) (B j))
    (hAB : ∀ i j, Commute (A i) (B j)) (hsum : ∑ i, (A i).comp (B i) = 1)
    (hAA' : ∀ i j, Commute (A' i) (A' j)) (hBB' : ∀ i j, Commute (B' i) (B' j))
    (hAB' : ∀ i j, Commute (A' i) (B' j)) (hsum' : ∑ i, (A' i).comp (B' i) = 1)
    (hA : ∀ i, IsCompactOperator (T.comp (A i) - (A' i).comp T))
    (hB : ∀ i, IsCompactOperator (T.comp (B i) - (B' i).comp T)) :
    IsCompactOperator ((arrayMap T (OddMask k)).comp
        (cliffordEquiv A B hAA hBB hAB hsum).toContinuousLinearMap -
      (cliffordEquiv A' B' hAA' hBB' hAB' hsum').toContinuousLinearMap.comp
        (arrayMap T (EvenMask k))) := by
  exact isCompactOperator_evenToOdd_commutator T A B A' B' hA hB

end
end LeanGeometry.CyclicClifford
