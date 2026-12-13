module

public import LeanGeometry.Ilmanen1995.GaussLevelCurvatureBudget
public import LeanGeometry.Ilmanen1995.MaterialLevelSelection
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Positivity

/-! # Choose Gauss thresholds successively in one curvature budget -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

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

variable [SecondCountableTopology M] [BorelSpace M] [Nonempty M] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On an actual immersed slice choose the Gauss thresholds in index order.
Each step retains the curvature-controlled arclength budget, crosses all
earlier levels transversely, and avoids all earlier pair intersections. -/
public theorem ProperImmersedSurfaceSlice.exists_sequential_gaussTilt_levels_with_arclength_budget
    (S : ProperImmersedSurfaceSlice M E)
    (hC3 : ∀ i, ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target)
    {N : ℕ} (e : Fin N → Fin 2 → E) (he : ∀ i, Orthonormal ℝ (e i))
    {δ a b : ℝ} (hδ : 0 < δ) (hab : a < b) (y : E) (r : ℝ) :
    let score (i : Fin N) := S.gaussTilt (e i) δ
    ∃ L : ∀ i, RegularMaterialScalarLevel S (score i),
      (∀ i, (L i).value ∈ Ioo a b) ∧
      (∀ i j x, x ∈ (S.charts j).source → score i x = (L i).value →
        fderiv ℝ (score i ∘ S.inverse j) (S.charts j x) ≠ 0) ∧
      (∀ i j, i < j → (L i).IsTransverseToValue (score j) (L j).value) ∧
      (∀ i j k, i < j → j < k → Disjoint
        (score i ⁻¹' {(L i).value} ∩ score j ⁻¹' {(L j).value}) (score k ⁻¹' {(L k).value})) ∧
      (∑ i, (L i).arclength (S.position ⁻¹' Metric.ball y r)) ≤ ENNReal.ofReal
        ((N : ℝ) * (32 * Real.sqrt (S.area.real (S.position ⁻¹' Metric.ball y r) *
          S.curvatureEnergyMeasure.real (Metric.ball y r)) / (b - a))) := by
  intro score
  let B := S.position ⁻¹' Metric.ball y r
  let Q := 32 * Real.sqrt (S.area.real B * S.curvatureEnergyMeasure.real (Metric.ball y r)) / (b - a)
  let A (i : Fin N) := RegularMaterialScalarLevel S (score i)
  let Reg (i : Fin N) (u : ℝ) := ∀ j x, x ∈ (S.charts j).source → score i x = u →
      fderiv ℝ (score i ∘ S.inverse j) (S.charts j x) ≠ 0
  let G (i : Fin N) (L : A i) :=
    L.value ∈ Ioo a b ∧ Reg i L.value ∧ L.arclength B ≤ ENNReal.ofReal Q
  let P (i j : Fin N) (L : A i) (L' : A j) := L.IsTransverseToValue (score j) L'.value
  let T (i j k : Fin N) (L : A i) (L' : A j) (L'' : A k) :=
    Disjoint (score i ⁻¹' {L.value} ∩ score j ⁻¹' {L'.value}) (score k ⁻¹' {L''.value})
  have hf (i : Fin N) : Continuous (score i) :=
    (contDiff_gaussTiltScore (e i) hδ).continuous.comp
      (continuous_subtype_val.comp S.continuous_tangentPlane)
  have hC (i : Fin N) (j : ℕ) : ContDiffOn ℝ 2 (score i ∘ S.inverse j) (S.charts j).target :=
    S.contDiffOn_gaussTilt_comp_inverse (e i) hδ j (hC3 j)
  have hC₁ (i : Fin N) (j : ℕ) : ContDiffOn ℝ 1 (score i ∘ S.inverse j) (S.charts j).target :=
    (hC i j).of_le (by norm_num)
  have hGrad (i : Fin N) (j : ℕ) (z : Plane) (hz : z ∈ (S.charts j).target) :
      ‖Huisken1990.chartGradient (S.position ∘ S.inverse j) frame (score i ∘ S.inverse j) z‖ ≤
        16 * Real.sqrt (S.secondFundamentalSq (S.inverse j z)) := by
    have hx : S.inverse j z ∈ (S.charts j).source :=
      (S.inverse_eq j hz).symm ▸ (S.charts j).map_target hz
    have hRep : S.charts j (S.inverse j z) = z := by
      rw [S.inverse_eq j hz, (S.charts j).right_inv hz]
    have hBasis : frame = (⇑(Module.Basis.finTwoProd ℝ)) := by
      funext l
      fin_cases l <;> simp
    simpa only [score,hBasis,hRep] using
      S.norm_chartGradient_gaussTilt_le (e i) (he i).norm_eq_one hδ hx (hC3 j)
  obtain ⟨L,hG,hP,hT⟩ := exists_fin_family_with_ordered_constraints A G P T (by
    intro k v _ hPrev
    let Old := {i : Fin N // i < k}
    let cross (i j : Old) :=
      score i.val ⁻¹' {(v i.val i.property).value} ∩ score j.val ⁻¹' {(v j.val j.property).value}
    have hTrans : ∀ᵐ u ∂volume, ∀ i : Old,
        (v i.val i.property).IsTransverseToValue (score k) u :=
      ae_all_iff.mpr fun i ↦
        (v i.val i.property).ae_vertical_fderiv_ne_zero_of_original (score k) (hC₁ k)
    have hAvoid : ∀ᵐ u ∂volume, ∀ i j : Old, i.val < j.val → u ∉ score k '' cross i j := by
      rw [ae_all_iff]
      intro i
      rw [ae_all_iff]
      intro j
      by_cases hij : i.val < j.val
      · have hDisc : IsDiscrete (cross i j) :=
          (v i.val i.property).isDiscrete_inter_of_isTransverseToValue (score j.val)
            (hC₁ j.val) (hPrev i.val j.val hij j.property)
        have hCount : (cross i j).Countable := IsLindelof.of_coe.countable_of_isDiscrete hDisc
        have hNull := (hCount.image (score k)).measure_zero (volume : Measure ℝ)
        exact (ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hNull)).mono
          (fun _ hu _ ↦ hu)
      · exact Eventually.of_forall fun _ hj ↦ (hij hj).elim
    have hReg : ∀ᵐ u ∂volume, Reg k u := S.ae_regular_gaussTilt (e k) hδ hC3
    obtain ⟨w,hw,⟨hwReg,hwTrans,hwAvoid⟩,hwBudget⟩ :=
      S.exists_regular_level_with_arclength_le_and_ae (score k) (hf k).measurable (hC k)
        (K := 16) (by norm_num) (hGrad k) y r hab (ae_restrict_of_ae (hReg.and (hTrans.and hAvoid)))
    refine ⟨w, ⟨hw, hwReg, ?_⟩, fun i hi ↦ hwTrans ⟨i,hi⟩, ?_⟩
    · simpa only [Q,B,show (2 * 16 : ℝ) = 32 by norm_num] using hwBudget
    · intro i j hij hj
      refine disjoint_left.mpr fun x hx hnew ↦ hwAvoid ⟨i,hij.trans hj⟩ ⟨j,hj⟩ hij ?_
      exact ⟨x,hx,hnew⟩)
  refine ⟨L,fun i ↦ (hG i).1,fun i ↦ (hG i).2.1,hP,hT,?_⟩
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  calc
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal Q := Finset.sum_le_sum fun i _ ↦ (hG i).2.2
    _ = ENNReal.ofReal ((N : ℝ) * Q) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
      simp [nsmul_eq_mul]

end Material

end LeanGeometry.Ilmanen1995
