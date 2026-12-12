module

public import LeanGeometry.GMT.QValued.DLSRegularity
public import LeanGeometry.GMT.QValued.DLSIntervalAffine
import LeanGeometry.GMT.QValued.DLSNoCrossing
import Mathlib.Analysis.Analytic.Constructions

/-! # Interior regularity of one-dimensional Dirichlet minimizers

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Definition 0.10, and the one-dimensional argument in the proof of
Proposition 3.22, pp. 51–52. Interior collision in an optimal affine
interpolation forces two sheets to be identical, including both endpoints.
Sheets may meet at a prescribed endpoint without being identical.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Q : ℕ} {a b : ℝ} {f : ℝ → Sym E Q}

/-- One labeling works throughout the interval. Equal sheets at one interior
point coincide throughout the closed interval. -/
theorem dls_interval_analytic_sheets (hab : a < b) (hf : IsIntervalDirMinimizing a b f) :
    ∃ u : Fin Q → ℝ → E,
      (∀ i, ∀ x, AnalyticAt ℝ (u i) x) ∧
      (∀ x ∈ Icc a b, (List.ofFn (fun i => u i x) : Multiset E) = (f x).val) ∧
      ∀ i j, u i = u j ∨ ∀ x ∈ Ioo a b, u i x ≠ u j x := by
  obtain ⟨A,B,hlabels,hcost⟩ := dls_interval_affine_sheets hab hf
  have ha : (List.ofFn A : Multiset E) = (f a).val := by
    simpa using hlabels a (left_mem_Icc.mpr hab.le)
  have hb : (List.ofFn B : Multiset E) = (f b).val := by
    simpa [div_self (sub_pos.mpr hab).ne'] using hlabels b (right_mem_Icc.mpr hab.le)
  have hopt (σ : Equiv.Perm (Fin Q)) : pairingCost A B ≤ pairingCost A (B ∘ σ) := by
    rw [hcost]
    exact matchingDist_le_pairingCost _ _ ha
      ((Multiset.coe_eq_coe.mpr (σ.ofFn_comp_perm _)).trans hb)
  let u (i : Fin Q) (x : ℝ) := AffineMap.lineMap (A i) (B i) ((x-a)/(b-a))
  refine ⟨u,?_,hlabels,?_⟩
  · intro i x
    have ht : AnalyticAt ℝ (fun t : ℝ => (t-a)/(b-a)) x :=
      (analyticAt_id.sub analyticAt_const).div analyticAt_const (sub_pos.mpr hab).ne'
    simp only [u, AffineMap.lineMap_apply_module']
    exact (ht.smul analyticAt_const).add analyticAt_const
  intro i j
  by_cases he : u i = u j
  · exact Or.inl he
  right
  intro x hx hc
  have ht : (x-a)/(b-a) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hab),
    (div_lt_one (sub_pos.mpr hab)).mpr (sub_lt_sub_right hx.2 a)⟩
  obtain ⟨hA,hB⟩ := optimal_pairing_no_crossing A B hopt (i := i) (j := j) ht hc
  exact he (by funext t; simp only [u,hA,hB])

/-- Every interior point is regular in the precise sense of Definition 0.10. -/
theorem dls_interval_singularSet_empty (hab : a < b) (hf : IsIntervalDirMinimizing a b f) :
    dlsSingularSet (Ioo a b) f = ∅ := by
  obtain ⟨u,hu,hlabels,hpair⟩ := dls_interval_analytic_sheets hab hf
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx,hbad⟩
  apply hbad
  refine ⟨Ioo a b,isOpen_Ioo,hx,Subset.rfl,u,fun i y _ => hu i y,?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact hlabels y (Ioo_subset_Icc_self hy)
  · intro i j
    rcases hpair i j with he | hd
    · exact Or.inl (fun y _ => congrFun he y)
    · exact Or.inr hd

/-- If all Q sheets meet at an interior point, the whole closed interval
consists of collapsed configurations. -/
theorem dls_interval_collapse (hab : a < b) (hf : IsIntervalDirMinimizing a b f)
    {x : ℝ} (hx : x ∈ Ioo a b) {P : E} (hp : f x = Sym.replicate Q P) :
    ∀ t ∈ Icc a b, ∃ y : E, f t = Sym.replicate Q y := by
  obtain ⟨u,_,hlabels,hpair⟩ := dls_interval_analytic_sheets hab hf
  have hmem (i : Fin Q) : u i x ∈ f x := by
    change u i x ∈ (f x).val
    rw [← hlabels x (Ioo_subset_Icc_self hx)]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have he (i : Fin Q) : u i x = P := (Sym.eq_replicate_iff.mp hp) _ (hmem i)
  have hu (i j : Fin Q) : u i = u j :=
    (hpair i j).resolve_right (fun h => h x hx ((he i).trans (he j).symm))
  intro t ht
  by_cases hQ : Nonempty (Fin Q)
  · obtain ⟨i⟩ := hQ
    refine ⟨u i t,Sym.eq_replicate_iff.mpr ?_⟩
    intro v hv
    change v ∈ (f t).val at hv
    rw [← hlabels t ht] at hv
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hv
    exact hj.symm.trans (congrFun (hu j i) t)
  · refine ⟨P,Sym.eq_replicate_iff.mpr ?_⟩
    intro v hv
    obtain ⟨j,_⟩ := (sheets_range (f t) v).mp hv
    exact (hQ ⟨j⟩).elim

end LeanGeometry.QValued
