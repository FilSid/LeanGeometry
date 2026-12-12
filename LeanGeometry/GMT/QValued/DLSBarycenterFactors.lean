module

public import LeanGeometry.GMT.QValued.DLSSobolevSplitting
public import LeanGeometry.GMT.QValued.DLSIntervalBarycenter
import LeanGeometry.GMT.QValued.HirschRetraction

/-! # Splitting a minimizer into centered and barycentric parts

DLS Lemma 3.23. Scaling the barycenter by √Q gives an isometry
onto the product of the centered configurations and one Euclidean
sheet. The reconstruction re-centers arbitrary competitors first.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set
attribute [local instance] matchingMetric
variable {Q n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
theorem dls_singleton_eq (T : Sym E 1) : Sym.replicate 1 (sheets T 0) = T := by
  apply Subtype.ext
  rw [Sym.val_replicate,← ofFn_sheets T]
  simp [List.ofFn_succ]

omit [InnerProductSpace ℝ E] in
theorem dls_singleton_value (x : E) : sheets (Sym.replicate 1 x) 0 = x := by
  have h := dls_singleton_eq (Sym.replicate 1 x)
  have hd := congrArg (fun y => matchingDist y (Sym.replicate 1 x)) h
  simpa [matchingDist_one_replicate] using hd

theorem sheetBarycenter_centered [NeZero Q] (T : Sym E Q) :
    sheetBarycenter (centeredSheets T) = 0 := by
  have he : centeredSheets T = T.map (· + -sheetBarycenter T) := by
    simp [centeredSheets,sub_eq_add_neg]
  rw [he,sheetBarycenter_add,add_neg_cancel]

theorem centeredSheets_idem [NeZero Q] (T : Sym E Q) :
    centeredSheets (centeredSheets T) = centeredSheets T := by
  change (centeredSheets T).map (fun x => x - sheetBarycenter (centeredSheets T)) = _
  simp [sheetBarycenter_centered]

/-- The single-sheet component in the orthogonal decomposition. -/
@[expose] def dlsScaledCenter (T : Sym E Q) : Sym E 1 :=
  Sym.replicate 1 (Real.sqrt Q • sheetBarycenter T)

/-- Center the first input before installing the new barycenter. -/
@[expose] def dlsRecenter (T : Sym E Q) (P : Sym E 1) : Sym E Q :=
  (centeredSheets T).map (· + (Real.sqrt Q)⁻¹ • sheets P 0)

variable [NeZero Q]

theorem dls_center_distance (S T : Sym E Q) :
    matchingDist (centeredSheets S) (centeredSheets T)^2 +
      matchingDist (dlsScaledCenter S) (dlsScaledCenter T)^2 = matchingDist S T ^ 2 := by
  rw [matchingDist_sq_centered_add S T,dlsScaledCenter,dlsScaledCenter,
    matchingDist_one_replicate,dist_eq_norm,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt (Nat.cast_nonneg _),dist_eq_norm]

theorem dls_recenter_eq (T : Sym E Q) :
    dlsRecenter (centeredSheets T) (dlsScaledCenter T) = T := by
  have hQ : Real.sqrt (Q:ℝ) ≠ 0 := by
    have h : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
    positivity
  rw [dlsRecenter,centeredSheets_idem,dlsScaledCenter,dls_singleton_value,inv_smul_smul₀ hQ]
  simp [centeredSheets,Sym.map_map]

theorem dls_recenter_short (A : Sym E Q) (B : Sym E 1) (A' : Sym E Q) (B' : Sym E 1) :
    matchingDist (dlsRecenter A B) (dlsRecenter A' B') ^ 2 ≤
      matchingDist A A' ^ 2 + matchingDist B B' ^ 2 := by
  have hQ : Real.sqrt (Q:ℝ) ≠ 0 := by
    have h : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
    positivity
  have hh (S : Sym E Q) (P : Sym E 1) : dlsScaledCenter (dlsRecenter S P) = P := by
    rw [dlsScaledCenter,dlsRecenter,sheetBarycenter_add,sheetBarycenter_centered,
      zero_add,smul_inv_smul₀ hQ,dls_singleton_eq]
  rw [← dls_center_distance,hh,hh,dlsRecenter,dlsRecenter,centeredSheets_add,
    centeredSheets_add,centeredSheets_idem,centeredSheets_idem]
  exact add_le_add ((le_add_of_nonneg_right (sq_nonneg _)).trans
    (dls_center_distance A A').le) le_rfl

/-- Both components minimize independently, in the full competitor classes. -/
theorem dls_minimizing_iff_centered [FiniteDimensional ℝ E] {Ω : Opens (Source (n+1))}
    {f : Source (n+1) → Sym E Q} (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set (Source (n+1)))) :
    IsDirMinimizing Ω f ↔ IsDirMinimizing Ω (centeredSheets ∘ f) ∧
      IsDirMinimizing Ω (dlsScaledCenter ∘ f) :=
  dls_minimizing_iff_factors h hb dls_recenter_short
    (fun A B => (dls_center_distance A B).le) dls_recenter_eq

end LeanGeometry.QValued
