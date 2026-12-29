module

public import LeanGeometry.Geometry.Kahler.DiracBochnerOperators
import LeanGeometry.Geometry.Kahler.DiracBochnerPartial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Topology.Instances.Matrix

/-!
# Locality and the product rule for the weighted Dirac operator

The operator reverses parity and kills the unit of the exterior algebra.
Its commutator with multiplication by a scalar function is a matrix acting
on the value of the section. It is independent of the weight and bounded
uniformly on compact sets where the metric is continuous and invertible.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter LeanGeometry.Exterior
open scoped ContDiff Matrix.Norms.Elementwise Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)

variable (G : (Fin n → ℂ) → M n) (L : (Fin n → ℂ) → ℝ)
  {u v : (Fin n → ℂ) → Finset (Fin n) → ℂ} {h : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}

/-- The symbol on the differential of a complex-valued multiplier. -/
@[expose] noncomputable def diracSymbol (G : V → M n) (h : V → ℂ) (z : V) : Spin n :=
  (∑ i, raisedBar G i h z • create i) - ∑ i, wirtinger h z (Pi.single i 1) • annihilate i

theorem polyDirac_congr (h : u =ᶠ[𝓝 z] v) : polyDirac G L u z = polyDirac G L v z := by
  simp only [polyDirac, polyDolbeault, polyCodifferential, raisedBar, weightedPartial,
    wirtinger, wirtingerBar, h.fderiv_eq, h.eq_of_nhds]

theorem polyDirac_add (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    polyDirac G L (fun y ↦ u y + v y) z = polyDirac G L u z + polyDirac G L v z := by
  have hb (x : V) :
      wirtingerBar (fun y ↦ u y + v y) z x = wirtingerBar u z x + wirtingerBar v z x := by
    unfold wirtingerBar
    rw [fderiv_fun_add hu hv]
    simp only [_root_.add_apply, smul_add]
    exact add_add_add_comm _ _ _ _
  have hp (i : Fin n) :
      weightedPartial L i (fun y ↦ u y + v y) z =
        weightedPartial L i u z + weightedPartial L i v z := by
    unfold weightedPartial wirtinger
    rw [fderiv_fun_add hu hv]
    simp only [_root_.add_apply, smul_add, add_sub_add_comm]
    exact add_add_add_comm _ _ _ _
  simp only [polyDirac, polyDolbeault, polyCodifferential, raisedBar, hb, hp, smul_add,
    Finset.sum_add_distrib, mulVec_add, neg_add]
  exact add_add_add_comm _ _ _ _

private theorem raisedBar_smul (i : Fin n) (hh : DifferentiableAt ℝ h z)
    (hu : DifferentiableAt ℝ u z) :
    raisedBar G i (fun y ↦ h y • u y) z =
      raisedBar G i h z • u z + h z • raisedBar G i u z := by
  have hb (x : V) : wirtingerBar (fun y ↦ h y • u y) z x =
      wirtingerBar h z x • u z + h z • wirtingerBar u z x := by
    unfold wirtingerBar
    rw [fderiv_fun_smul hh hu]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul]
    module
  simp only [raisedBar, hb, smul_add, Finset.sum_add_distrib, Finset.sum_smul, smul_assoc,
    Finset.smul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _)

/-- The commutator acts by the symbol on the undifferentiated section. -/
theorem polyDirac_smul (hh : DifferentiableAt ℝ h z) (hu : DifferentiableAt ℝ u z) :
    polyDirac G L (fun y ↦ h y • u y) z =
      h z • polyDirac G L u z + diracSymbol G h z *ᵥ u z := by
  simp only [polyDirac, polyDolbeault, polyCodifferential, raisedBar_smul G _ hh hu,
    weightedPartial_smul L _ hh hu, diracSymbol, mulVec_add, mulVec_smul, smul_add, smul_neg,
    Finset.sum_add_distrib, Finset.smul_sum, sub_mulVec, sum_mulVec, smul_mulVec]
  abel

theorem polyDirac_const_smul (c : ℂ) (hu : DifferentiableAt ℝ u z) :
    polyDirac G L (fun y ↦ c • u y) z = c • polyDirac G L u z := by
  rw [polyDirac_smul G L (differentiableAt_const c) hu]
  simp only [diracSymbol, raisedBar, wirtinger, wirtingerBar, fderiv_const_apply,
    _root_.zero_apply, smul_zero, sub_zero, Finset.sum_const_zero,
    zero_smul, zero_mulVec, add_zero]

/-- The constant unit in degree zero is always in the kernel, for any weight. -/
theorem polyDirac_vacuum (z : V) :
    polyDirac G L (fun _ ↦ Pi.single ∅ 1) z = 0 := by
  have h (i : Fin n) : annihilate i *ᵥ Pi.single ∅ 1 = 0 := by
    rw [mulVec_single_one]
    funext J
    rw [Matrix.col_apply, annihilate_apply, ite_eq_right (Finset.notMem_empty _), Pi.zero_apply]
  simp only [polyDirac, polyDolbeault, polyCodifferential, raisedBar, weightedPartial, wirtinger,
    wirtingerBar, fderiv_const_apply, _root_.zero_apply, smul_zero, zero_add,
    sub_zero, Finset.sum_const_zero, mulVec_zero, mulVec_smul, h, neg_zero]

private theorem fderiv_coord_eq_zero (J : Finset (Fin n))
    (he : ∀ᶠ y in 𝓝 z, u y J = 0) (x : V) : fderiv ℝ u z x J = 0 := by
  by_cases hu : DifferentiableAt ℝ u z
  · have h : (fun y ↦ u y J) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := he
    have hd := h.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_apply hu, fderiv_const_apply] at hd
    exact congrArg (fun d : V →L[ℝ] ℂ ↦ d x) hd
  · rw [fderiv_zero_of_not_differentiableAt hu, _root_.zero_apply, Pi.zero_apply]

/-- A germ supported in one parity has Dirac derivative in the opposite parity. -/
theorem polyDirac_parity {b : ℕ}
    (hgrade : ∀ᶠ y in 𝓝 z, ∀ J : Finset (Fin n), J.card % 2 ≠ b → u y J = 0)
    (I : Finset (Fin n)) (hI : I.card % 2 ≠ (b + 1) % 2) : polyDirac G L u z I = 0 := by
  have he (J : Finset (Fin n)) (hJ : J.card % 2 ≠ b) : ∀ᶠ y in 𝓝 z, u y J = 0 :=
    hgrade.mono fun _ h ↦ h J hJ
  have hd (J : Finset (Fin n)) (hJ : J.card % 2 ≠ b) := fderiv_coord_eq_zero J (he J hJ)
  have hb : polyDolbeault G u z I = 0 := by
    rw [polyDolbeault, Finset.sum_apply]
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun J _ ↦ ?_
    change create i I J * raisedBar G i u z J = 0
    rw [create_apply]
    split
    · rw [zero_mul]
    · next hi =>
      split
      · next hIJ =>
        have hc := (congrArg Finset.card hIJ).trans (Finset.card_insert_of_notMem hi)
        have hJ : J.card % 2 ≠ b := by omega
        simp only [raisedBar, Finset.sum_apply, Pi.smul_apply, wirtingerBar, Pi.add_apply,
          hd J hJ, smul_zero, add_zero, Finset.sum_const_zero, mul_zero]
      · rw [zero_mul]
  have hp : polyCodifferential L u z I = 0 := by
    rw [polyCodifferential, Pi.neg_apply, Finset.sum_apply, neg_eq_zero]
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun J _ ↦ ?_
    change annihilate i I J * weightedPartial L i u z J = 0
    rw [annihilate_apply]
    split
    · next hi =>
      split
      · next hIJ =>
        have hc : I.card + 1 = J.card := by rw [hIJ, Finset.card_erase_add_one hi]
        have hJ : J.card % 2 ≠ b := by omega
        have hz : u z J = 0 := (he J hJ).self_of_nhds
        simp only [weightedPartial, Pi.add_apply, wirtinger, Pi.smul_apply, Pi.sub_apply,
          hd J hJ, hz, smul_zero, sub_zero, add_zero, mul_zero]
      · rw [zero_mul]
    · rw [zero_mul]
  rw [polyDirac, Pi.add_apply, hb, hp, zero_add]

variable {G : (Fin n → ℂ) → M n} {K : Set (Fin n → ℂ)}

/-- Only continuity of the metric and first derivatives of the multiplier are required. -/
theorem continuousAt_diracSymbol (hG : ContinuousAt G z) (hunit : IsUnit (G z))
    (hh : ContDiffAt ℝ 1 h z) : ContinuousAt (diracSymbol G h) z := by
  have hi : ContinuousAt (fun y ↦ (G y)⁻¹) z := by
    have hd : ContinuousAt Ring.inverse (G z).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
    exact (continuousAt_matrix_inv _ hd).comp hG
  have hd (x : V) : ContinuousAt (fun y ↦ fderiv ℝ h y x) z :=
    (hh.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hb (i : Fin n) : ContinuousAt (raisedBar G i h) z := by
    unfold ContinuousAt raisedBar
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    have he : ContinuousAt (fun y ↦ (G y)⁻¹ i j) z :=
      continuousAt_pi.mp (continuousAt_pi.mp hi i) j
    exact (he.smul (((hd _).add ((hd _).const_smul I)).const_smul (2 : ℂ)⁻¹)).tendsto
  have hp (x : V) : ContinuousAt (fun y ↦ wirtinger h y x) z :=
    ((hd x).sub ((hd (I • x)).const_smul I)).const_smul (2 : ℂ)⁻¹
  unfold ContinuousAt diracSymbol
  refine Tendsto.sub (tendsto_finsetSum _ fun i _ ↦ ?_) (tendsto_finsetSum _ fun i _ ↦ ?_)
  · exact ((hb i).smul continuousAt_const).tendsto
  · exact ((hp _).smul continuousAt_const).tendsto

/-- A single bound on the multiplication commutator works for every section over a compact set. -/
theorem exists_bound_diracSymbol (hK : IsCompact K) (hG : ∀ z ∈ K, ContinuousAt G z)
    (hunit : ∀ z ∈ K, IsUnit (G z)) (hh : ∀ z ∈ K, ContDiffAt ℝ 1 h z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ v : W, ‖diracSymbol G h z *ᵥ v‖ ≤ C * ‖v‖ := by
  let T : Spin n →L[ℂ] W →L[ℂ] W :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
      Matrix.toLin'.toLinearMap)
  have ht : ContinuousOn (fun y ↦ T (diracSymbol G h y)) K := fun z hz ↦
    (T.continuous.continuousAt.comp (continuousAt_diracSymbol (hG z hz) (hunit z hz)
      (hh z hz))).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ht
  refine ⟨max C 0, le_max_right _ _, fun y hy v ↦ ?_⟩
  exact ((T (diracSymbol G h y)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hC y hy).trans (le_max_left _ _)) (norm_nonneg _))

end LeanGeometry.Kahler
end
