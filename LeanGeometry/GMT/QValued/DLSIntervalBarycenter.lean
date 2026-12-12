module

public import LeanGeometry.GMT.QValued.DLSIntervalAffine
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Barycenters and affine translations of interval minimizers

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Lemma 3.23 (pp. 49–50) on a bounded interval. We express one-dimensional
harmonic data as the affine interpolant of its two endpoints. The orthogonal
splitting of the matching cost shows directly that translating each endpoint
configuration preserves its optimal pairings.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set
open scoped RealInnerProductSpace
attribute [local instance] matchingMetric

variable {Q : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Arithmetic average of the Q points, counting all multiplicities. -/
@[expose] def sheetBarycenter (T : Sym E Q) : E := (Q:ℝ)⁻¹ • ∑ i, sheets T i

/-- Translate each sheet by the negative of its own configuration's average. -/
@[expose] def centeredSheets (T : Sym E Q) : Sym E Q := T.map (fun x => x-sheetBarycenter T)

theorem sheetBarycenter_of_labels {T : Sym E Q} {u : Fin Q → E}
    (hu : (List.ofFn u : Multiset E) = T.val) : sheetBarycenter T = (Q:ℝ)⁻¹ • ∑ i, u i := by
  obtain ⟨p,rfl⟩ := enumeration_perm (hu.trans (ofFn_sheets _).symm)
  exact congrArg ((Q:ℝ)⁻¹ • ·) (Equiv.sum_comp p (sheets T)).symm

theorem centeredSheets_of_labels {T : Sym E Q} {u : Fin Q → E}
    (hu : (List.ofFn u : Multiset E) = T.val) :
    (List.ofFn (fun i => u i-sheetBarycenter T) : Multiset E) = (centeredSheets T).val := by
  change (List.ofFn ((fun x => x-sheetBarycenter T) ∘ u) : Multiset E) = Multiset.map _ T.val
  rw [←List.map_ofFn,←Multiset.map_coe,hu]

theorem sum_sq_barycenter_split [NeZero Q] (u : Fin Q → E) :
    let m := (Q:ℝ)⁻¹ • ∑ i, u i
    ∑ i, ‖u i‖^2 = (∑ i, ‖u i-m‖^2)+(Q:ℝ)*‖m‖^2 := by
  let m := (Q:ℝ)⁻¹ • ∑ i, u i
  have H : ∑ i, u i = (Q:ℝ) • m := by simp [m,smul_smul,NeZero.ne Q]
  have J : (∑ i, inner ℝ (u i) m) = (Q:ℝ)*‖m‖^2 := by
    rw [←sum_inner,H,real_inner_smul_left,real_inner_self_eq_norm_sq]
  change _ = (∑ i, ‖u i-m‖^2)+_
  simp only [norm_sub_sq_real,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,J,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

private theorem pairing_split [NeZero Q] {S T : Sym E Q} {u v : Fin Q → E}
    (hu : (List.ofFn u : Multiset E) = S.val) (hv : (List.ofFn v : Multiset E) = T.val) :
    (pairingCost u v)^2 =
      (pairingCost (fun i => u i-sheetBarycenter S) (fun i => v i-sheetBarycenter T))^2 +
      (Q:ℝ)*dist (sheetBarycenter S) (sheetBarycenter T)^2 := by
  have H := sum_sq_barycenter_split (fun i => u i-v i)
  have hs : (Q:ℝ)⁻¹ • ∑ i, (u i-v i) = sheetBarycenter S-sheetBarycenter T := by
    rw [sheetBarycenter_of_labels hu,sheetBarycenter_of_labels hv,Finset.sum_sub_distrib,smul_sub]
  have hl (i) : (u i-sheetBarycenter S)-(v i-sheetBarycenter T) =
      (u i-v i)-(sheetBarycenter S-sheetBarycenter T) := by abel
  rw [pairingCost_eq,pairingCost_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [dist_eq_norm,hl]
  dsimp only at H
  rwa [hs] at H

omit [InnerProductSpace ℝ E] in
private theorem translated_labels {T : Sym E Q} {u : Fin Q → E}
    (hu : (List.ofFn u : Multiset E) = T.val) (P : E) :
    (List.ofFn (fun i => u i + P) : Multiset E) = (T.map (· + P)).val := by
  change (List.ofFn ((· + P) ∘ u) : Multiset E) = Multiset.map _ T.val
  rw [← List.map_ofFn, ← Multiset.map_coe, hu]

/-- Translation commutes with the average of a nonempty configuration. -/
theorem sheetBarycenter_add [NeZero Q] (T : Sym E Q) (P : E) :
    sheetBarycenter (T.map (· + P)) = sheetBarycenter T + P := by
  rw [sheetBarycenter_of_labels (translated_labels (ofFn_sheets T) P)]
  simp [sheetBarycenter, Finset.sum_add_distrib, smul_add, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, NeZero.ne Q]

/-- The centered configuration is unchanged by a common translation. -/
theorem centeredSheets_add [NeZero Q] (T : Sym E Q) (P : E) :
    centeredSheets (T.map (· + P)) = centeredSheets T := by
  simp [centeredSheets,Sym.map_map,sheetBarycenter_add]

private theorem recover_labels {T : Sym E Q} {u : Fin Q → E}
    (hu : (List.ofFn u : Multiset E) = (centeredSheets T).val) :
    (List.ofFn (fun i => u i + sheetBarycenter T) : Multiset E) = T.val := by
  rw [translated_labels hu]
  simp [centeredSheets,Sym.map_map]

omit [InnerProductSpace ℝ E] in
private theorem optimal_labels (S T : Sym E Q) :
    ∃ u v : Fin Q → E, (List.ofFn u : Multiset E) = S.val ∧
      (List.ofFn v : Multiset E) = T.val ∧ pairingCost u v = matchingDist S T := by
  obtain ⟨p,hp⟩ := matchingDist_attained S T
  exact ⟨sheets S,sheets T ∘ p,ofFn_sheets S,
    (Multiset.coe_eq_coe.mpr (p.ofFn_comp_perm _)).trans (ofFn_sheets T),
    (pairingCost_eq _ _).trans hp.symm⟩

/-- Orthogonal splitting of the squared distance into its centered and
barycentric contributions. The latter is independent of the matching. -/
theorem matchingDist_sq_centered_add [NeZero Q] (S T : Sym E Q) :
    (matchingDist S T)^2 = (matchingDist (centeredSheets S) (centeredSheets T))^2 +
      (Q:ℝ) * (dist (sheetBarycenter S) (sheetBarycenter T))^2 := by
  apply le_antisymm
  · obtain ⟨u,v,hu,hv,he⟩ := optimal_labels (centeredSheets S) (centeredSheets T)
    have hs := pairing_split (recover_labels hu) (recover_labels hv)
    simp only [add_sub_cancel_right] at hs
    rw [← he, ← hs]
    exact pow_le_pow_left₀ (dist_nonneg (x := S) (y := T))
      (matchingDist_le_pairingCost S T (recover_labels hu) (recover_labels hv)) 2
  · obtain ⟨u,v,hu,hv,he⟩ := optimal_labels S T
    rw [← he,pairing_split hu hv]
    exact add_le_add_left (pow_le_pow_left₀ (dist_nonneg (x := centeredSheets S)
      (y := centeredSheets T)) (matchingDist_le_pairingCost _ _
        (centeredSheets_of_labels hu) (centeredSheets_of_labels hv)) 2) _

private theorem optimal_iff_centered [NeZero Q] {S T : Sym E Q} {u v : Fin Q → E}
    (hu : (List.ofFn u : Multiset E) = S.val) (hv : (List.ofFn v : Multiset E) = T.val) :
    pairingCost u v = matchingDist S T ↔
      pairingCost (fun i => u i - sheetBarycenter S) (fun i => v i - sheetBarycenter T) =
        matchingDist (centeredSheets S) (centeredSheets T) := by
  have hn (x y : Fin Q → E) : 0 ≤ pairingCost x y := dist_nonneg
  have hm (A B : Sym E Q) : 0 ≤ matchingDist A B := dist_nonneg (x := A) (y := B)
  rw [← sq_eq_sq₀ (hn u v) (hm S T),pairing_split hu hv,matchingDist_sq_centered_add,
    add_left_inj,sq_eq_sq₀ (hn _ _) (hm _ _)]

/-- Translating all labels on each side by independent vectors preserves
optimality of a matching. -/
theorem optimal_pairing_add [NeZero Q] {S T : Sym E Q} {u v : Fin Q → E}
    (hu : (List.ofFn u : Multiset E) = S.val) (hv : (List.ofFn v : Multiset E) = T.val)
    (hopt : pairingCost u v = matchingDist S T) (P R : E) :
    pairingCost (fun i => u i + P) (fun i => v i + R) =
      matchingDist (S.map (· + P)) (T.map (· + R)) := by
  rw [optimal_iff_centered (translated_labels hu P) (translated_labels hv R)]
  simpa only [sheetBarycenter_add,add_sub_add_right_eq_sub,centeredSheets_add]
    using (optimal_iff_centered hu hv).mp hopt

variable {a b : ℝ} {f : ℝ → Sym E Q}

private theorem affine_labels_endpoints {A B : Fin Q → E} (hab : a < b)
    (hv : ∀ t ∈ Icc a b,
      (List.ofFn (fun i => AffineMap.lineMap (A i) (B i) ((t-a)/(b-a))) : Multiset E) =
        (f t).val) :
    (List.ofFn A : Multiset E) = (f a).val ∧ (List.ofFn B : Multiset E) = (f b).val := by
  constructor
  · simpa using hv a (left_mem_Icc.mpr hab.le)
  · have h := hv b (right_mem_Icc.mpr hab.le)
    rw [div_self (sub_pos.mpr hab).ne'] at h
    simpa using h

variable [FiniteDimensional ℝ E]

/-- DLS Lemma 3.23(a) on an interval. The average is the affine map
joining the two endpoint averages. -/
theorem IsIntervalDirMinimizing.barycenter_affine (hab : a < b)
    (hf : IsIntervalDirMinimizing a b f) (t : ℝ) (ht : t ∈ Icc a b) :
    sheetBarycenter (f t) =
      AffineMap.lineMap (sheetBarycenter (f a)) (sheetBarycenter (f b)) ((t-a)/(b-a)) := by
  obtain ⟨A,B,hv,_⟩ := dls_interval_affine_sheets hab hf
  obtain ⟨ha,hb⟩ := affine_labels_endpoints hab hv
  rw [sheetBarycenter_of_labels (hv t ht),sheetBarycenter_of_labels ha,
    sheetBarycenter_of_labels hb]
  simp only [AffineMap.lineMap_apply_module,Finset.sum_add_distrib,← Finset.smul_sum,smul_add]
  rw [smul_comm ((Q : ℝ)⁻¹) (1 - (t-a)/(b-a)),smul_comm ((Q : ℝ)⁻¹) ((t-a)/(b-a))]

/-- DLS Lemma 3.23(b) on an interval. Add the same affine function to
every sheet. Its endpoint values P and R are arbitrary. -/
theorem IsIntervalDirMinimizing.add_affine [NeZero Q] (hab : a < b)
    (hf : IsIntervalDirMinimizing a b f) (P R : E) :
    IsIntervalDirMinimizing a b
      (fun t => (f t).map (fun z => z + AffineMap.lineMap P R ((t-a)/(b-a)))) := by
  obtain ⟨A,B,hv,hcost⟩ := dls_interval_affine_sheets hab hf
  obtain ⟨ha,hb⟩ := affine_labels_endpoints hab hv
  apply (dls_interval_minimizing_iff_affine_sheets hab _).mpr
  refine ⟨fun i => A i + P, fun i => B i + R, ?_, ?_⟩
  · intro t ht
    have h := translated_labels (hv t ht) (AffineMap.lineMap P R ((t-a)/(b-a)))
    simp only [AffineMap.lineMap_apply_module, smul_add] at h ⊢
    simp_rw [add_add_add_comm ((1 - (t-a)/(b-a)) • _) ((1 - (t-a)/(b-a)) • P)]
    exact h
  · rw [div_self (sub_pos.mpr hab).ne']
    simpa using optimal_pairing_add ha hb hcost P R

/-- Subtracting the pointwise barycenter preserves interval minimality. -/
theorem IsIntervalDirMinimizing.centered [NeZero Q] (hab : a < b)
    (hf : IsIntervalDirMinimizing a b f) :
    IsIntervalDirMinimizing a b (fun t => centeredSheets (f t)) := by
  obtain ⟨A,B,hv,hcost⟩ := dls_interval_affine_sheets hab hf
  obtain ⟨ha,hb⟩ := affine_labels_endpoints hab hv
  apply (dls_interval_minimizing_iff_affine_sheets hab _).mpr
  refine ⟨fun i => A i - sheetBarycenter (f a), fun i => B i - sheetBarycenter (f b),
    ?_, (optimal_iff_centered ha hb).mp hcost⟩
  intro t ht
  have h := centeredSheets_of_labels (hv t ht)
  rw [hf.barycenter_affine hab t ht] at h
  simp only [AffineMap.lineMap_apply_module, smul_sub, sub_add_sub_comm]
  simpa only [AffineMap.lineMap_apply_module] using h

end LeanGeometry.QValued
