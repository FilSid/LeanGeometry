module

public import LeanGeometry.Ilmanen1995.MixedScalarLevelCharts

/-! # Successive material levels and transverse intersections -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

local notation "Plane" => ℝ × ℝ

private theorem exists_fin_family_with_ordered_constraints {n : ℕ}
    (A : Fin n → Type*) (G : ∀ i, A i → Prop)
    (P : ∀ i j, A i → A j → Prop) (T : ∀ i j k, A i → A j → A k → Prop)
    (step : ∀ (k : Fin n) (v : ∀ i : Fin n, i < k → A i),
      (∀ i hi, G i (v i hi)) →
      (∀ i j (hij : i < j) (hj : j < k), P i j (v i (hij.trans hj)) (v j hj)) →
      ∃ w : A k, G k w ∧ (∀ i hi, P i k (v i hi) w) ∧
        (∀ i j (hij : i < j) (hj : j < k), T i j k (v i (hij.trans hj)) (v j hj) w)) :
    ∃ v : ∀ i, A i, (∀ i, G i (v i)) ∧
      (∀ i j, i < j → P i j (v i) (v j)) ∧
      ∀ i j k, i < j → j < k → T i j k (v i) (v j) (v k) := by
  classical
  have hPrefix (m : ℕ) (hm : m ≤ n) :
      ∃ v : ∀ i : Fin n, i.val < m → A i,
        (∀ i hi, G i (v i hi)) ∧
        (∀ i j (hij : i < j) (hj : j.val < m), P i j (v i (Nat.lt_trans hij hj)) (v j hj)) ∧
        ∀ i j k (hij : i < j) (hjk : j < k) (hk : k.val < m),
          T i j k (v i (Nat.lt_trans (Fin.lt_trans hij hjk) hk)) (v j (Nat.lt_trans hjk hk)) (v k hk) := by
    induction m with
    | zero =>
      refine ⟨fun i hi ↦ (Nat.not_lt_zero _ hi).elim, ?_, ?_, ?_⟩
      · exact fun i hi ↦ (Nat.not_lt_zero _ hi).elim
      · exact fun i j hij hj ↦ (Nat.not_lt_zero _ hj).elim
      · exact fun i j k hij hjk hk ↦ (Nat.not_lt_zero _ hk).elim
    | succ m ih =>
      obtain ⟨v,hG,hP,hT⟩ := ih (Nat.le_of_succ_le hm)
      let k : Fin n := ⟨m, Nat.lt_of_succ_le hm⟩
      obtain ⟨w,hw,hwP,hwT⟩ := step k v hG hP
      let u (i : Fin n) (hi : i.val < m+1) : A i :=
        if hold : i.val < m then v i hold
        else (Fin.ext (by change m = i.val; omega) : k = i) ▸ w
      have huOld (i : Fin n) (hi : i.val < m) (hi' : i.val < m+1) : u i hi' = v i hi := by
        simp only [u, dite_eq_left hi]
      have huNew (hk : k.val < m+1) : u k hk = w := by
        simp [u, k]
      have eqNew {i : Fin n} (hi : i.val < m+1) (hn : ¬ i.val < m) : i = k :=
        Fin.ext (by change i.val = m; omega)
      refine ⟨u, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hold : i.val < m
        · rw [huOld i hold hi]
          exact hG i hold
        · have hEq := eqNew hi hold
          subst i
          rw [huNew hi]
          exact hw
      · intro i j hij hj
        by_cases hold : j.val < m
        · rw [huOld j hold hj, huOld i (Nat.lt_trans hij hold) (Nat.lt_trans hij hj)]
          exact hP i j hij hold
        · have hEq := eqNew hj hold
          subst j
          rw [huNew hj, huOld i hij (Nat.lt_trans hij hj)]
          exact hwP i hij
      · intro i j l hij hjl hl
        by_cases hold : l.val < m
        · rw [huOld l hold hl, huOld j (Nat.lt_trans hjl hold) (Nat.lt_trans hjl hl),
            huOld i (Nat.lt_trans (Fin.lt_trans hij hjl) hold) (Nat.lt_trans (Fin.lt_trans hij hjl) hl)]
          exact hT i j l hij hjl hold
        · have hEq := eqNew hl hold
          subst l
          rw [huNew hl, huOld j hjl (Nat.lt_trans hjl hl),
            huOld i (hij.trans hjl) (Nat.lt_trans (Fin.lt_trans hij hjl) hl)]
          exact hwT i j hij hjl
  obtain ⟨v,hG,hP,hT⟩ := hPrefix n le_rfl
  exact ⟨fun i ↦ v i i.isLt, fun i ↦ hG i i.isLt,
    fun i j hij ↦ hP i j hij j.isLt, fun i j k hij hjk ↦ hT i j k hij hjk k.isLt⟩

section Material

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {f : M → ℝ}

namespace RegularMaterialScalarLevel

/-- A second material scalar has nonzero derivative along the old level
at every intersection, tested in the old level's product charts. -/
@[expose] public def IsTransverseToValue
    (L : RegularMaterialScalarLevel S f) (g : M → ℝ) (u : ℝ) : Prop :=
  ∀ i t, (L.value,t) ∈ (L.charts i).target → g (L.inverse i (L.value,t)) = u →
    fderiv ℝ (g ∘ L.inverse i) (L.value,t) (0,1) ≠ 0

/-- A transverse pair has a discrete material intersection. -/
public theorem isDiscrete_inter_of_isTransverseToValue
    (L : RegularMaterialScalarLevel S f) (g : M → ℝ)
    (hg : ∀ i, ContDiffOn ℝ 1 (g ∘ S.inverse i) (S.charts i).target)
    {u : ℝ} (h : L.IsTransverseToValue g u) :
    IsDiscrete (f ⁻¹' {L.value} ∩ g ⁻¹' {u}) :=
  L.isDiscrete_inter_level_of_vertical_fderiv_ne_zero g
    (L.contDiffOn_comp_inverse_of_original g hg) h

/-- In a compact material window the intersections of two continuous
transverse levels are finite. -/
public theorem finite_inter_compact_of_isTransverseToValue
    (L : RegularMaterialScalarLevel S f) (hf : Continuous f) {g : M → ℝ} (hgC : Continuous g)
    (hg : ∀ i, ContDiffOn ℝ 1 (g ∘ S.inverse i) (S.charts i).target)
    {u : ℝ} (h : L.IsTransverseToValue g u)
    {D : Set M} (hD : IsCompact D) :
    (D ∩ (f ⁻¹' {L.value} ∩ g ⁻¹' {u})).Finite := by
  have hK : IsCompact (D ∩ (f ⁻¹' {L.value} ∩ g ⁻¹' {u})) := hD.inter_right ((isClosed_singleton.preimage hf).inter (isClosed_singleton.preimage hgC))
  exact hK.finite ((L.isDiscrete_inter_of_isTransverseToValue g hg h).mono inter_subset_right)

end RegularMaterialScalarLevel

end Material

end LeanGeometry.Ilmanen1995
