module

public import LeanGeometry.Geometry.Kahler.DiracBochnerPartial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # The square of the weighted Dirac operator

Commutation of the raised derivatives and of the weighted partials gives the two
square-zero identities. In the mixed terms the canonical anticommutation relation
picks out the trace, leaving one commutator acting on each exterior index.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex LeanGeometry.Exterior
open scoped ContDiff Manifold Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)
variable {z : Fin n → ℂ} {u : (Fin n → ℂ) → (Finset (Fin n) → ℂ)} {L : (Fin n → ℂ) → ℝ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] {w : ↥(closedForms n X)}

private theorem diff_mulVec (A : Spin n) (hu : DifferentiableAt ℝ u z) :
    DifferentiableAt ℝ (fun y ↦ A *ᵥ u y) z :=
  (A.mulVecLin.toContinuousLinearMap.restrictScalars ℝ).differentiableAt.comp z hu

private theorem diff_sum {Y : Fin n → V → W} (A : Fin n → Spin n)
    (hY : ∀ i, DifferentiableAt ℝ (Y i) z) :
    DifferentiableAt ℝ (fun y ↦ ∑ i, A i *ᵥ Y i y) z :=
  DifferentiableAt.fun_sum fun i _ ↦ diff_mulVec (A i) (hY i)

private theorem bar_sum {Y : Fin n → V → W} (G : V → M n) (k : Fin n)
    (A : Fin n → Spin n) (hY : ∀ i, DifferentiableAt ℝ (Y i) z) :
    raisedBar G k (fun y ↦ ∑ i, A i *ᵥ Y i y) z =
      ∑ i, A i *ᵥ raisedBar G k (Y i) z := by
  have hm (i : Fin n) (v : V) :
      wirtingerBar (fun y ↦ A i *ᵥ Y i y) z v = A i *ᵥ wirtingerBar (Y i) z v :=
    wirtingerBar_comp_clm (A i).mulVecLin.toContinuousLinearMap (hY i) v
  have he (v : V) : wirtingerBar (fun y ↦ ∑ i, A i *ᵥ Y i y) z v =
      ∑ i, A i *ᵥ wirtingerBar (Y i) z v := by
    simp_rw [← hm]
    unfold wirtingerBar
    rw [fderiv_fun_sum (fun i _ ↦ diff_mulVec (A i) (hY i))]
    simp only [_root_.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  simp only [raisedBar, he, Finset.smul_sum, mulVec_sum, mulVec_smul]
  exact Finset.sum_comm

private theorem partial_sum {Y : Fin n → V → W} (L : V → ℝ) (k : Fin n)
    (A : Fin n → Spin n) (hY : ∀ i, DifferentiableAt ℝ (Y i) z) :
    weightedPartial L k (fun y ↦ ∑ i, A i *ᵥ Y i y) z =
      ∑ i, A i *ᵥ weightedPartial L k (Y i) z := by
  have hm (i : Fin n) (v : V) :
      wirtinger (fun y ↦ A i *ᵥ Y i y) z v = A i *ᵥ wirtinger (Y i) z v :=
    wirtinger_comp_clm (A i).mulVecLin.toContinuousLinearMap (hY i) v
  have he (v : V) : wirtinger (fun y ↦ ∑ i, A i *ᵥ Y i y) z v =
      ∑ i, A i *ᵥ wirtinger (Y i) z v := by
    simp_rw [← hm]
    unfold wirtinger
    rw [fderiv_fun_sum (fun i _ ↦ diff_mulVec (A i) (hY i))]
    simp only [_root_.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
  simp only [weightedPartial, he, Finset.smul_sum, mulVec_add, mulVec_smul,
    Finset.sum_add_distrib]

private theorem bar_neg (G : V → M n) (k : Fin n) (u : V → W) (z : V) :
    raisedBar G k (fun y ↦ -u y) z = -raisedBar G k u z := by
  simp only [raisedBar, wirtingerBar, fderiv_fun_neg, _root_.neg_apply, smul_neg,
    ← neg_add, Finset.sum_neg_distrib]

private theorem partial_neg (L : V → ℝ) (k : Fin n) (u : V → W) (z : V) :
    weightedPartial L k (fun y ↦ -u y) z = -weightedPartial L k u z := by
  simp only [weightedPartial, wirtinger, fderiv_fun_neg, _root_.neg_apply, smul_neg,
    neg_sub_neg]
  rw [← neg_sub, smul_neg, neg_add]

private theorem antisymm_sum (A : Fin n → Spin n) (v : Fin n → Fin n → W)
    (hA : ∀ i j, A i * A j + A j * A i = 0) (hv : ∀ i j, v i j = v j i) :
    (∑ i, ∑ j, (A i * A j) *ᵥ v i j) = 0 := by
  let T := ∑ i, ∑ j, (A i * A j) *ᵥ v i j
  have h : T + T = 0 := by
    unfold T
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hv i j, ← add_mulVec, hA, zero_mulVec]
  change T = 0
  calc
    T = (2 : ℂ)⁻¹ • (T + T) := by module
    _ = 0 := by rw [h, smul_zero]

/-- The raised Dolbeault differential squares to zero. -/
theorem IsPositiveForm.polyDolbeault_sq (hw : IsPositiveForm w)
    (e : Chart n X) (hz : z ∈ e.val.target) (hu : ContDiffAt ℝ 2 u z) :
    polyDolbeault (metricMatrix w e) (polyDolbeault (metricMatrix w e) u) z = 0 := by
  let G := metricMatrix w e
  have he (k : Fin n) : raisedBar G k (polyDolbeault G u) z =
      ∑ i, create i *ᵥ raisedBar G k (raisedBar G i u) z :=
    bar_sum G k create (hw.raisedBar_differentiableAt e hz hu)
  change polyDolbeault G (polyDolbeault G u) z = 0
  rw [polyDolbeault]
  simp only [he, mulVec_sum, mulVec_mulVec]
  exact antisymm_sum create (fun i j ↦ raisedBar G i (raisedBar G j u) z)
    create_create_add (hw.raisedBar_comm e hz hu)

/-- Nilpotence of the weighted codifferential for an arbitrary log weight. -/
theorem polyCodifferential_sq (hL : ContDiffAt ℝ 2 L z) (hu : ContDiffAt ℝ 2 u z) :
    polyCodifferential L (polyCodifferential L u) z = 0 := by
  have he (k : Fin n) : weightedPartial L k (polyCodifferential L u) z =
      -(∑ i, annihilate i *ᵥ weightedPartial L k (weightedPartial L i u) z) := by
    unfold polyCodifferential
    rw [partial_neg, partial_sum L k annihilate
      (weightedPartial_differentiableAt hL hu)]
  rw [polyCodifferential]
  simp only [he, mulVec_neg, mulVec_sum, mulVec_mulVec, Finset.sum_neg_distrib, neg_neg]
  exact antisymm_sum annihilate (fun i j ↦ weightedPartial L i (weightedPartial L j u) z)
    annihilate_annihilate_add (weightedPartial_comm hL hu)


private theorem bar_add {v : V → W} (G : V → M n) (k : Fin n)
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    raisedBar G k (fun y ↦ u y + v y) z = raisedBar G k u z + raisedBar G k v z := by
  have he (x : V) :
      wirtingerBar (fun y ↦ u y + v y) z x = wirtingerBar u z x + wirtingerBar v z x := by
    unfold wirtingerBar
    rw [fderiv_fun_add hu hv]
    simp only [_root_.add_apply, smul_add]
    exact add_add_add_comm _ _ _ _
  simp only [raisedBar, he, smul_add, Finset.sum_add_distrib]

private theorem partial_add {v : V → W} (L : V → ℝ) (k : Fin n)
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    weightedPartial L k (fun y ↦ u y + v y) z =
      weightedPartial L k u z + weightedPartial L k v z := by
  unfold weightedPartial wirtinger
  rw [fderiv_fun_add hu hv]
  simp only [_root_.add_apply, smul_add, add_sub_add_comm]
  exact add_add_add_comm _ _ _ _

/-- Only the two mixed terms remain in the square of the Dirac operator. -/
theorem IsPositiveForm.polyDirac_sq_mixed (hw : IsPositiveForm w)
    (e : Chart n X) (hz : z ∈ e.val.target) (hL : ContDiffAt ℝ 2 L z)
    (hu : ContDiffAt ℝ 2 u z) :
    let G := metricMatrix w e
    polyDirac G L (polyDirac G L u) z = polyDolbeault G (polyCodifferential L u) z +
      polyCodifferential L (polyDolbeault G u) z := by
  intro G
  have hd : DifferentiableAt ℝ (polyDolbeault G u) z :=
    diff_sum create (hw.raisedBar_differentiableAt e hz hu)
  have hc : DifferentiableAt ℝ (polyCodifferential L u) z :=
    (diff_sum annihilate (weightedPartial_differentiableAt hL hu)).neg
  have h₁ : polyDolbeault G (polyDirac G L u) z =
      polyDolbeault G (polyDolbeault G u) z + polyDolbeault G (polyCodifferential L u) z := by
    unfold polyDirac
    rw [polyDolbeault]
    simp only [bar_add G _ hd hc, mulVec_add, Finset.sum_add_distrib]
    rfl
  have h₂ : polyCodifferential L (polyDirac G L u) z =
      polyCodifferential L (polyDolbeault G u) z +
        polyCodifferential L (polyCodifferential L u) z := by
    unfold polyDirac
    rw [polyCodifferential]
    simp only [partial_add L _ hd hc, mulVec_add, Finset.sum_add_distrib, neg_add]
    rfl
  rw [polyDirac, h₁, h₂, hw.polyDolbeault_sq e hz hu, polyCodifferential_sq hL hu,
    zero_add, add_zero]


private theorem contract_pair (i k : Fin n) (x y : W) :
    -((create i * annihilate k) *ᵥ x) + -((annihilate k * create i) *ᵥ y) =
      (create i * annihilate k) *ᵥ (y - x) - (if k = i then y else 0) := by
  have h : (if k = i then y else 0) =
      (annihilate k * create i + create i * annihilate k) *ᵥ y := by
    rw [annihilate_create_add]
    split
    · rw [one_mulVec]
    · rw [zero_mulVec]
  rw [h, add_mulVec, mulVec_sub]
  abel

private theorem contract_sum (X Y : Fin n → Fin n → W) :
    -(∑ i, ∑ k, (create i * annihilate k) *ᵥ X i k) +
      -(∑ k, ∑ i, (annihilate k * create i) *ᵥ Y i k) =
      (∑ i, ∑ k, (create i * annihilate k) *ᵥ (Y i k - X i k)) - ∑ i, Y i i := by
  conv_lhs => rhs; arg 1; rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, contract_pair,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem dirac_sq_commutator (hw : IsPositiveForm w) (e : Chart n X)
    (hz : z ∈ e.val.target) (hL : ContDiffAt ℝ 2 L z) (hu : ContDiffAt ℝ 2 u z) :
    let G := metricMatrix w e
    polyDirac G L (polyDirac G L u) z =
      (∑ i, ∑ k, (create i * annihilate k) *ᵥ
        (weightedPartial L k (raisedBar G i u) z - raisedBar G i (weightedPartial L k u) z)) -
        ∑ i, weightedPartial L i (raisedBar G i u) z := by
  intro G
  have hc (i : Fin n) : raisedBar G i (polyCodifferential L u) z =
      -(∑ k, annihilate k *ᵥ raisedBar G i (weightedPartial L k u) z) := by
    unfold polyCodifferential
    rw [bar_neg, bar_sum G i annihilate (weightedPartial_differentiableAt hL hu)]
  have hd (k : Fin n) : weightedPartial L k (polyDolbeault G u) z =
      ∑ i, create i *ᵥ weightedPartial L k (raisedBar G i u) z :=
    partial_sum L k create (hw.raisedBar_differentiableAt e hz hu)
  rw [hw.polyDirac_sq_mixed e hz hL hu, polyDolbeault, polyCodifferential]
  unfold G at hc hd
  simp only [hc, hd, mulVec_neg, mulVec_sum, mulVec_mulVec, Finset.sum_neg_distrib]
  exact contract_sum (fun i k ↦ raisedBar G i (weightedPartial L k u) z)
    (fun i k ↦ weightedPartial L k (raisedBar G i u) z)

private theorem sum_connection (Γ : Fin n → M n) (Y : Fin n → W) (v : W) :
    (∑ i, ∑ k, (create i * annihilate k) *ᵥ
      ((if k = i then v else 0) - ∑ l, Γ l i k • Y l)) =
      (Matrix.diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ v) -
      ∑ l, infinitesimal (Γ l) *ᵥ Y l := by
  have h (i k : Fin n) : (create i * annihilate k) *ᵥ (if k = i then v else 0) =
      if k = i then (create i * annihilate k) *ᵥ v else 0 := by
    split
    · rfl
    · rw [mulVec_zero]
  simp only [mulVec_sub, h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ← sum_create_mul_annihilate, sum_mulVec, infinitesimal_apply, mulVec_sum,
    mulVec_smul, smul_mulVec]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Local square with Chern connection in the holomorphic divergence.
If `Ric + ddᶜ f = a • ω`, the zeroth order term acts by `a` times the degree. -/
theorem IsPositiveForm.polyDirac_sq_connection_of_ricci_add_ddC_eq [IsManifold 𝓘(ℂ, V) ω X]
    {f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯} {a : ℝ} (hw : IsPositiveForm w)
    (hRic : hw.ricci + ddC n X f = a • w)
    (e : Chart n X) (hz : z ∈ e.val.target) (hu : ContDiffAt ℝ 2 u z) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    polyDirac G L (polyDirac G L u) z =
      -(∑ i, (infinitesimal (chernSymbol w e z i) *ᵥ raisedBar G i u z +
        weightedPartial L i (raisedBar G i u) z)) +
      (a : ℂ) • (Matrix.diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ u z) := by
  intro G L
  have hL : ContDiffAt ℝ 2 L z := (hw.chartLogWeight_smooth f e hz).of_le (by simp)
  rw [dirac_sq_commutator hw e hz hL hu]
  unfold L
  simp only [hw.weightedPartial_raisedBar_of_ricci_add_ddC_eq hRic e hz hu]
  rw [sum_connection (chernSymbol w e z) (fun i ↦ raisedBar G i u z), mulVec_smul,
    Finset.sum_add_distrib]
  abel

/-- The Kähler–Ricci shrinker specialization of
`IsPositiveForm.polyDirac_sq_connection_of_ricci_add_ddC_eq`. -/
theorem IsKahlerRicciShrinker.polyDirac_sq_connection [IsManifold 𝓘(ℂ, V) ω X]
    [T3Space X] {f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (e : Chart n X) (hz : z ∈ e.val.target) (hu : ContDiffAt ℝ 2 u z) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    polyDirac G L (polyDirac G L u) z =
      -(∑ i, (infinitesimal (chernSymbol w e z i) *ᵥ raisedBar G i u z +
        weightedPartial L i (raisedBar G i u) z)) +
      (a : ℂ) • (Matrix.diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ u z) :=
  IsPositiveForm.polyDirac_sq_connection_of_ricci_add_ddC_eq hs.positive hs.equation e hz hu

end LeanGeometry.Kahler
