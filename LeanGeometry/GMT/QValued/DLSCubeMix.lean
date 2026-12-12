module

public import LeanGeometry.GMT.QValued.DLSCubeSmooth

/-! # Mixing the local centers over the faces of a Euclidean cube -/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Metric
open scoped NNReal
attribute [local instance] matchingMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type*} [Fintype I] {Q : ℕ} {r s D R : ℝ}
variable [NeZero Q] {T S : I → Sym E Q} {w v : I → ℝ} {A B : Sym E Q}
local notation "L" => dlsGapBound Q

@[expose] def dlsMix (T : I → Sym E Q) (w : I → ℝ) (r : ℝ) (A : Sym E Q) :=
  A.map fun a => dlsMean w (fun i => dlsSmoothSheet (T i) r a)

omit [NeZero Q] [NormedSpace ℝ E] in
private theorem labeled_change (A B : Sym E Q) (F G : E → E) (hD : 0 ≤ D)
    (h : ∀ i j, dist (sheets A i) (sheets B j) ≤ dist A B →
      dist (F (sheets A i)) (G (sheets B j)) ≤ D) :
    dist (A.map F) (B.map G) ≤ Q * D := by
  obtain ⟨p,hp⟩ := dls_match_sheets A B
  have h₁ : forgetLabels (WithLp.toLp 2 (F ∘ sheets A)) = A.map F := by
    apply Subtype.ext
    change (List.ofFn (F ∘ sheets A) : Multiset E) = A.val.map F
    rw [← ofFn_sheets A,Multiset.map_coe,List.map_ofFn]
  have h₂ : forgetLabels (WithLp.toLp 2 (G ∘ (sheets B ∘ p))) = B.map G := by
    apply Subtype.ext
    change (List.ofFn (G ∘ (sheets B ∘ p)) : Multiset E) = B.val.map G
    rw [← List.map_ofFn,← Multiset.map_coe,Multiset.coe_eq_coe.mpr (p.ofFn_comp_perm _),
      ofFn_sheets]
  rw [← h₁,← h₂]
  exact dls_match_of_labels hD fun i => h i (p i) (hp i)

omit [NeZero Q] [NormedSpace ℝ E] in
private theorem close_sheet (h : dist A B ≤ 4*r) (i : Fin Q) :
    ∃ j, dist (sheets A i) (sheets B j) ≤ 4*r := by
  obtain ⟨p,hp⟩ := dls_match_sheets A B
  exact ⟨p i,(hp i).trans h⟩

theorem dlsMix_near (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (ht : ∀ i, 0 < w i → dist A (T i) ≤ 4*r) :
    dist (dlsMix T w r A) A ≤ Q * (L*r) := by
  have hL := dlsGapBound_pos Q
  have he : A.map id = A := Sym.map_id A
  unfold dlsMix
  conv_lhs => rhs; rw [← he]
  refine labeled_change A A _ id (by positivity) ?_
  intro i j hij
  rw [dist_self] at hij
  have hij' := dist_le_zero.mp hij
  rw [id_eq,← hij']
  exact dlsMean_near hw hw' fun k hk => dlsSmoothSheet_near hr (close_sheet (ht k hk) i)

@[expose] def dlsMixCost (Q : ℕ) : ℝ :=
  (Q:ℝ) * (dlsSmoothCost Q + 12 * (2 * dlsGapBound Q + 8))

theorem dlsMix_close (hr : 0 < r) (hs : 0 < s) (hD : D ≤ r)
    (hrs : |r-s| ≤ D) (hsmall : L * D ≤ r)
    (hAB : dist A B ≤ 8*r)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (hv : ∀ i, 0 ≤ v i) (hv' : ∑ i, v i = 1)
    (ht : ∀ i, 0 < w i → dist A (T i) ≤ 4*r)
    (hu : ∀ i, 0 < v i → dist B (S i) ≤ 4*s)
    (hle : ∀ i, dist (T i) (S i) ≤ D)
    (hvar : r * (∑ i, |w i-v i|) ≤ 12*D) :
    dist (dlsMix T w r A) (dlsMix S v s B) ≤ dlsMixCost Q * D := by
  have hD₀ := (abs_nonneg _).trans hrs
  have hL := dlsGapBound_pos Q
  have hC := dlsSmoothCost_pos Q
  unfold dlsMix dlsMixCost
  rw [mul_assoc (Q:ℝ)]
  refine labeled_change A B _ _ (by positivity) ?_
  intro i j hij
  have hab := hij.trans hAB
  have hsr : s ≤ 2*r := by linarith [(abs_le.mp hrs).1]
  let M := (2*L+8)*r
  have h₁ (k : I) (hk : 0 < w k) :
      dist (dlsSmoothSheet (T k) r (sheets A i)) (sheets A i) ≤ M :=
    (dlsSmoothSheet_near hr (close_sheet (ht k hk) i)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hr.le)
  have h₂ (k : I) (hk : 0 < v k) :
      dist (dlsSmoothSheet (S k) s (sheets B j)) (sheets A i) ≤ M := by
    refine (dist_triangle _ (sheets B j) _).trans ((add_le_add
      (dlsSmoothSheet_near hs (close_sheet (hu k hk) j)) ((dist_comm ..).le.trans hab)).trans ?_)
    unfold M
    linarith only [mul_le_mul_of_nonneg_left hsr hL.le]
  refine (dlsMean_compare hw hw' hv hv' (mul_nonneg hC.le hD₀) h₁ h₂
    (fun k hk hk' => dlsSmoothSheet_close hr hs (close_sheet (ht k hk) i)
      (close_sheet (hu k hk') j) hab (hle k) hD hrs hsmall)).trans ?_
  unfold M
  linarith only [mul_le_mul_of_nonneg_right hvar (show 0 ≤ 2*L+8 by positivity)]

end LeanGeometry.QValued
