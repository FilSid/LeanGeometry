module

public import LeanGeometry.GMT.QValued.DLSCubeSmooth

/-!
# Intrinsic common centers for two Q-tuples

Smooth each sheet of either input using the first tuple at scale equal
to the matching distance. Matched sheets have exactly the same center.
Linear motion of individual sheets towards these centers gives two
paths meeting in the middle, without any continuous choice of matching.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Metric
open scoped NNReal
attribute [local instance] matchingMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : ℕ} {A B T S : Sym E Q} {a b : E} {D r s t : ℝ}

omit [NormedSpace ℝ E] in
private theorem map_dist {φ ψ : E → E} (hD : 0 ≤ D)
    (h : ∀ i j, dist (sheets A i) (sheets B j) ≤ dist A B →
      dist (φ (sheets A i)) (ψ (sheets B j)) ≤ D) :
    dist (A.map φ) (B.map ψ) ≤ (Q:ℝ) * D := by
  obtain ⟨p,hp⟩ := dls_match_sheets A B
  have he (U : Sym E Q) (f : E → E) (σ : Equiv.Perm (Fin Q)) :
      U.map f = forgetLabels (WithLp.toLp 2 ((f ∘ sheets U) ∘ σ)) := by
    apply Sym.ext
    change Multiset.map f U.val = (List.ofFn ((f ∘ sheets U) ∘ σ) : Multiset E)
    rw [Multiset.coe_eq_coe.mpr (σ.ofFn_comp_perm _),← List.map_ofFn,
      ← Multiset.map_coe,ofFn_sheets]
  rw [he A φ (Equiv.refl _),he B ψ p]
  exact dls_match_of_labels hD fun i => h i _ (hp i)

omit [NormedSpace ℝ E] in
private theorem near_sheet (h : dist A T ≤ r) (i : Fin Q) :
    ∃ j, dist (sheets A i) (sheets T j) ≤ 4*r := by
  obtain ⟨p,hp⟩ := dls_match_sheets A T
  exact ⟨p i,(hp i).trans (by linarith [dist_nonneg (x:=A) (y:=T)])⟩

variable [NeZero Q]

private def center (T : Sym E Q) (r : ℝ) (a : E) :=
  if 0 < r then dlsSmoothSheet T r a else a

private def M (Q : ℕ) : ℝ := 1 + |dlsGapBound Q| + |dlsSmoothCost Q|

private theorem M_bounds (Q : ℕ) :
    1 ≤ M Q ∧ dlsGapBound Q ≤ M Q ∧ dlsSmoothCost Q ≤ M Q := by
  unfold M
  refine ⟨?_,?_,?_⟩ <;> linarith [abs_nonneg (dlsGapBound Q),abs_nonneg (dlsSmoothCost Q),
    le_abs_self (dlsGapBound Q),le_abs_self (dlsSmoothCost Q)]

private theorem near (hr : 0 ≤ r) (ha : ∃ i, dist a (sheets T i) ≤ 4*r) :
    dist (center T r a) a ≤ M Q * r := by
  unfold center
  split
  · exact (dlsSmoothSheet_near (by assumption) ha).trans
      (mul_le_mul_of_nonneg_right (M_bounds Q).2.1 hr)
  rw [dist_self]
  exact mul_nonneg (zero_le_one.trans (M_bounds Q).1) hr

private theorem center_dist (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : ∃ i, dist a (sheets T i) ≤ 4*r) (hb : ∃ i, dist b (sheets S i) ≤ 4*s)
    (hab : dist a b ≤ D) (ht : dist T S ≤ D) (hrs : |r-s| ≤ D) :
    dist (center T r a) (center S s b) ≤ (1 + M Q * (2*M Q + 1)) * D := by
  obtain ⟨h₁,h₂,h₃⟩ := M_bounds Q
  have hM := zero_le_one.trans h₁
  have hD := dist_nonneg.trans hab
  rcases le_or_gt r (M Q * D) with h|h
  · have hsum : r+s ≤ (2*M Q + 1) * D := by linarith [(abs_le.mp hrs).1]
    have h' := near hs hb
    rw [dist_comm] at h'
    refine (dist_triangle4 _ a b _).trans ?_
    linarith only [near hr ha,h',hab,mul_le_mul_of_nonneg_left hsum hM]
  have hsmall := (le_mul_of_one_le_left hD h₁).trans_lt h
  have hpos := hD.trans_lt hsmall
  have hpos' : 0 < s := by linarith [(abs_le.mp hrs).2]
  rw [center,center,ite_eq_left hpos,ite_eq_left hpos']
  refine (dlsSmoothSheet_close hpos hpos' ha hb (by linarith) ht hsmall.le hrs
    ((mul_le_mul_of_nonneg_right h₂ hD).trans h.le)).trans ?_
  apply mul_le_mul_of_nonneg_right _ hD
  nlinarith [sq_nonneg (M Q)]

/-- Affine motion of the sheets of A towards the centers determined by T and r. -/
def dlsCenterPath (T : Sym E Q) (r t : ℝ) (A : Sym E Q) :=
  A.map fun a => a + t • (center T r a - a)

theorem dlsCenterPath_start (T A : Sym E Q) (r : ℝ) :
    dlsCenterPath T r 0 A = A := by
  simp only [dlsCenterPath,zero_smul,add_zero]
  exact Sym.map_id A

theorem dlsCenterPath_meet (T S : Sym E Q) :
    dlsCenterPath T (dist T S) 1 T = dlsCenterPath T (dist T S) 1 S := by
  by_cases h : T = S
  · rw [h]
  have hd := dist_pos.mpr h
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  rw [← mul_zero (Q:ℝ)]
  apply map_dist le_rfl
  intro i j hij
  have ha : ∃ k, dist (sheets T i) (sheets T k) ≤ 4 * dist T S :=
    ⟨i,by rw [dist_self]; positivity⟩
  have hb := near_sheet (show dist S T ≤ dist T S from (dist_comm ..).le) j
  have hh := dlsSmoothSheet_close hd hd ha hb (by linarith : dist (sheets T i) (sheets S j)
    ≤ 8 * dist T S) (D:=0) (by rw [dist_self]) hd.le (by simp) (by simp [hd.le])
  simp only [one_smul,add_sub_cancel,center,ite_eq_left hd]
  rwa [mul_zero] at hh


/-- A common bound for the spatial Lipschitz constant and relative speed. -/
def dlsCenterCost (Q : ℕ) : ℝ≥0 :=
  ⟨(Q:ℝ) * (2 + M Q * (2*M Q + 1)),
    by have h := zero_le_one.trans (M_bounds Q).1; positivity⟩

theorem dlsCenterPath_space (ht : t ∈ Icc 0 1) (hA : dist A T ≤ r) (hB : dist B S ≤ s)
    (h : dist A B ≤ D) (h' : dist T S ≤ D) (hrs : |r-s| ≤ D) :
    dist (dlsCenterPath T r t A) (dlsCenterPath S s t B) ≤ dlsCenterCost Q * D := by
  have hD := dist_nonneg.trans h
  have hM := zero_le_one.trans (M_bounds Q).1
  change _ ≤ (Q:ℝ) * (2 + M Q * (2*M Q + 1)) * D
  rw [mul_assoc]
  apply map_dist (by positivity)
  intro i j hij
  let x := sheets A i
  let y := sheets B j
  have hxy : dist x y ≤ D := hij.trans h
  have hc := center_dist (dist_nonneg.trans hA) (dist_nonneg.trans hB)
    (near_sheet hA i) (near_sheet hB j) hxy h' hrs
  have he (a b : E) : a + t • (b-a) = (1-t) • a + t • b := by
    rw [sub_smul,one_smul,smul_sub]
    abel
  rw [he,he]
  refine (dist_add_add_le _ _ _ _).trans ?_
  rw [dist_smul₀,dist_smul₀,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
    Real.norm_of_nonneg ht.1]
  have h₁ := (mul_le_of_le_one_left dist_nonneg (sub_le_self 1 ht.1)).trans hxy
  have h₂ := (mul_le_of_le_one_left dist_nonneg ht.2).trans hc
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem dlsCenterPath_time (hA : dist A T ≤ r) (s t : ℝ) :
    dist (dlsCenterPath T r s A) (dlsCenterPath T r t A) ≤ dlsCenterCost Q * |s-t| * r := by
  have hM := zero_le_one.trans (M_bounds Q).1
  have hr := dist_nonneg.trans hA
  change _ ≤ (Q:ℝ) * (2 + M Q * (2*M Q + 1)) * |s-t| * r
  rw [mul_assoc,mul_assoc]
  apply map_dist (by positivity)
  intro i j hij
  rw [dist_self] at hij
  have he := dist_eq_zero.mp (le_antisymm hij dist_nonneg)
  rw [← he,dist_add_left,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,← dist_eq_norm]
  rw [mul_left_comm _ |s-t| r]
  exact mul_le_mul_of_nonneg_left ((near hr (near_sheet hA i)).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (M Q)]) hr)) (abs_nonneg _)

end LeanGeometry.QValued
