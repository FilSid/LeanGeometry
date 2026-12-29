module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

/-! # Determinant pencils for two ordered Hermitian forms

Put the positive form in an orthonormal frame and diagonalize the
semidefinite one in the same frame. This computes the determinant ratio
and detects idempotence without a choice of measurable eigenvectors.
-/

public section
namespace LeanGeometry

open Matrix Unitary Set Filter
open scoped MatrixOrder ComplexOrder Topology

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem exists_diagonal_pair {W A : Mat} (hw : W.PosDef)
    (ha : A.PosSemidef) (hle : (W - A).PosSemidef) :
    ∃ (T : Mat) (l : Fin n → ℝ), Tᴴ * W * T = 1 ∧
      Tᴴ * A * T = diagonal (fun i ↦ (l i : ℂ)) ∧ ∀ i, l i ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hw.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose] at hR
  have hu : IsUnit R.det := by
    have h := (Matrix.isUnit_iff_isUnit_det W).mp hw.isUnit
    rw [hR, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_right h
  have hi : (R⁻¹)ᴴ * W * R⁻¹ = 1 := by
    rw [hR, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hu,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_nonsing_inv _ hu]
  let B := (R⁻¹)ᴴ * A * R⁻¹
  have hb : B.PosSemidef := ha.conjTranspose_mul_mul_same _
  let U := hb.isHermitian.eigenvectorUnitary
  let l := hb.isHermitian.eigenvalues
  let T : Mat := R⁻¹ * U
  have hT (C : Mat) : Tᴴ * C * T = star (U : Mat) * ((R⁻¹)ᴴ * C * R⁻¹) * (U : Mat) := by
    unfold T
    rw [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hW : Tᴴ * W * T = 1 := by
    rw [hT, hi, Matrix.mul_one, coe_star_mul_self]
  have hA : Tᴴ * A * T = diagonal (fun i ↦ (l i : ℂ)) := by
    rw [hT]
    change star (U : Mat) * B * (U : Mat) = _
    have hB : B = (U : Mat) * diagonal (fun i ↦ (l i : ℂ)) * star (U : Mat) :=
      hb.isHermitian.spectral_theorem
    rw [hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, coe_star_mul_self,
      Matrix.one_mul, Matrix.mul_assoc, coe_star_mul_self, Matrix.mul_one]
  have h := hle.conjTranspose_mul_mul_same T
  rw [Matrix.mul_sub, Matrix.sub_mul, hW, hA, ← Matrix.diagonal_one, Matrix.diagonal_sub,
    Matrix.posSemidef_diagonal_iff] at h
  refine ⟨T,l,hW,hA,fun i ↦ ⟨hb.eigenvalues_nonneg i, ?_⟩⟩
  have hu' : (l i : ℂ) ≤ 1 := sub_nonneg.mp (h i)
  exact (Complex.le_def.mp hu').1

private theorem det_pencil_of_diagonal_pair {W A T : Mat} {l : Fin n → ℝ}
    (hw : W.PosDef) (hW : Tᴴ * W * T = 1)
    (hA : Tᴴ * A * T = diagonal (fun i ↦ (l i : ℂ))) (u : ℝ) :
    (u • W + (1 - u) • A).det.re / W.det.re = ∏ i, (u + (1 - u) * l i) := by
  let C := u • W + (1 - u) • A
  have h : Tᴴ * C * T = diagonal (fun i ↦ ((u + (1 - u) * l i : ℝ) : ℂ)) := by
    unfold C
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, hW, hA, ← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_add]
    simp only [Pi.smul_apply, Complex.real_smul, mul_one, Complex.ofReal_add,
      Complex.ofReal_mul]
  have hd : ((∏ i, (u + (1 - u) * l i) : ℝ) : ℂ) * W.det = C.det := by
    rw [Complex.ofReal_prod, ← Matrix.det_diagonal, ← h, Matrix.det_mul, Matrix.det_mul]
    have hw' := congrArg Matrix.det hW
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at hw'
    calc
      _ = (Tᴴ.det * W.det * T.det) * C.det := by ring
      _ = _ := by rw [hw', one_mul]
  rw [div_eq_iff (Complex.pos_iff.mp hw.det_pos).1.ne']
  exact (congrArg Complex.re hd).symm.trans (Complex.re_ofReal_mul _ _)

private theorem projection_of_diagonal_pair {W A T : Mat} {l : Fin n → ℝ}
    (hW : Tᴴ * W * T = 1) (hA : Tᴴ * A * T = diagonal (fun i ↦ (l i : ℂ)))
    (hl : ∀ i, l i ≠ 0 → l i = 1) :
    let P := W⁻¹ * A
    P ^ 2 = P ∧ P.trace = ((Finset.univ.filter (fun i ↦ l i ≠ 0)).card : ℂ) := by
  let D : Mat := diagonal (fun i ↦ (l i : ℂ))
  let L := Tᴴ * W
  have he : L * T = 1 := hW
  have he' : T * L = 1 := mul_eq_one_comm.mp he
  have hi : W⁻¹ = T * Tᴴ := Matrix.inv_eq_left_inv (by rw [Matrix.mul_assoc]; exact he')
  have hd : D * D = D := by
    unfold D
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : l i = 0
    · simp only [h, Complex.ofReal_zero, zero_mul]
    simp only [hl i h, Complex.ofReal_one, one_mul]
  have hP : W⁻¹ * A = T * D * L := by
    rw [hi, show D = Tᴴ * A * T from hA.symm]
    simp only [Matrix.mul_assoc, he', Matrix.mul_one]
  dsimp only
  rw [hP]
  constructor
  · calc
      _ = T * D * (L * T) * D * L := by simp only [sq, Matrix.mul_assoc]
      _ = T * D * L := by rw [he, Matrix.mul_one, Matrix.mul_assoc T D D, hd]
  rw [Matrix.trace_mul_cycle, he, Matrix.one_mul]
  unfold D
  rw [trace_diagonal]
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : l i = 0
  · simp only [h, Complex.ofReal_zero, ne_eq, not_true_eq_false, ite_false]
  rw [ite_eq_left h, hl i h, Complex.ofReal_one]

/-- A single real spectrum computes a whole determinant pencil. If its
nonzero entries are one, the relative matrix is a projection with the
corresponding complex trace. -/
private theorem exists_spectrum_of_ordered_forms {W A : Mat} (hw : W.PosDef)
    (ha : A.PosSemidef) (hle : (W - A).PosSemidef) :
    ∃ l : Fin n → ℝ, (∀ i, l i ∈ Icc (0 : ℝ) 1) ∧
      (∀ u : ℝ, (u • W + (1 - u) • A).det.re / W.det.re =
        ∏ i, (u + (1 - u) * l i)) ∧
      ((∀ i, l i ≠ 0 → l i = 1) →
        let P := W⁻¹ * A
        P ^ 2 = P ∧ P.trace = ((Finset.univ.filter (fun i ↦ l i ≠ 0)).card : ℂ)) := by
  obtain ⟨T,l,hW,hA,hl⟩ := exists_diagonal_pair hw ha hle
  exact ⟨l,hl,det_pencil_of_diagonal_pair hw hW hA, projection_of_diagonal_pair hW hA⟩


private theorem normalized_pencil_eq (l : Fin n → ℝ) {u : ℝ} (hu : 0 < u) :
    let s := Finset.univ.filter fun i ↦ l i ≠ 0
    u ^ s.card * (∏ i, (u + (1 - u) * l i)) / u ^ n = ∏ i ∈ s, (u + (1 - u) * l i) := by
  intro s
  let t := Finset.univ.filter fun i ↦ ¬l i ≠ 0
  have hcard : s.card + t.card = n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ l i ≠ 0))
  have ht : (∏ i ∈ t, (u + (1 - u) * l i)) = u ^ t.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hz : l i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
    rw [hz, mul_zero, add_zero]
  have hp := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ l i ≠ 0)
    (fun i ↦ u + (1 - u) * l i)
  rw [div_eq_iff (pow_ne_zero _ hu.ne'), ← hp, ht, congrArg (u ^ ·) hcard.symm, pow_add]
  ring

private theorem pencil_le_one {l : Fin n → ℝ} (hl : ∀ i, l i ∈ Icc (0 : ℝ) 1)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : Finset (Fin n)) :
    (∏ i ∈ s, (u + (1 - u) * l i)) ∈ Icc (0 : ℝ) 1 := by
  have hn (i : Fin n) : 0 ≤ u + (1 - u) * l i :=
    add_nonneg hu.1 (mul_nonneg (sub_nonneg.mpr hu.2) (hl i).1)
  refine ⟨Finset.prod_nonneg (fun i _ ↦ hn i), Finset.prod_le_one₀ (fun i _ ↦ hn i) ?_⟩
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (hl i).2 (sub_nonneg.mpr hu.2)]

/-- For a positive form W dominating A, there is an order of
rescaling with a strictly positive finite leading coefficient. At this
order the ratio is at most one on the whole interval, and equality of
the leading coefficient forces idempotence and the corresponding trace. -/
theorem exists_det_ratio_order {W A : Mat} (hw : W.PosDef)
    (ha : A.PosSemidef) (hle : (W - A).PosSemidef) :
    let D := fun u : ℝ ↦ (u • W + (1 - u) • A).det.re / W.det.re
    ∃ r : ℕ, r ≤ n ∧ ∃ c : ℝ, c ∈ Ioc (0 : ℝ) 1 ∧
      (∀ u ∈ Ioc (0 : ℝ) 1, u ^ r * D u / u ^ n ∈ Icc (0 : ℝ) 1) ∧
      Tendsto (fun u : ℝ ↦ u ^ r * D u / u ^ n) (𝓝[>] 0) (𝓝 c) ∧
      (c = 1 → let P := W⁻¹ * A
        P ^ 2 = P ∧ P.trace = (r : ℂ)) := by
  intro D
  obtain ⟨l,hl,hd,hp⟩ := exists_spectrum_of_ordered_forms hw ha hle
  let s := Finset.univ.filter fun i ↦ l i ≠ 0
  have hcard : s.card ≤ n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le Finset.univ (fun i ↦ l i ≠ 0)
  have he (u : ℝ) (hu : 0 < u) :
      u ^ s.card * D u / u ^ n = ∏ i ∈ s, (u + (1 - u) * l i) := by
    unfold D
    rw [hd]
    exact normalized_pencil_eq l hu
  have hle' (t : Finset (Fin n)) : ∏ i ∈ t, l i ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ (hl i).1) (fun i _ ↦ (hl i).2)
  refine ⟨s.card,hcard,∏ i ∈ s, l i,⟨Finset.prod_pos (fun i hi ↦
    lt_of_le_of_ne (hl i).1 (Finset.mem_filter.mp hi).2.symm), hle' s⟩, ?_, ?_, ?_⟩
  · intro u hu
    rw [he u hu.1]
    exact pencil_le_one hl ⟨hu.1.le, hu.2⟩ _
  · have hc : Continuous (fun u : ℝ ↦ ∏ i ∈ s, (u + (1 - u) * l i)) := by fun_prop
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [sub_zero, one_mul, zero_add] at ht
    exact ht.congr' (eventually_mem_nhdsWithin.mono fun u hu ↦ (he u hu).symm)
  intro hc
  apply hp
  intro i hi
  have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
  have hb := mul_le_mul_of_nonneg_left (hle' (s.erase i)) (hl i).1
  rw [Finset.mul_prod_erase s l his, hc, mul_one] at hb
  exact le_antisymm (hl i).2 hb


/-- An extra power of the scale makes the corresponding leading
coefficient vanish, unless the two exponents agree. -/
theorem tendsto_higher_ratio_order {D : ℝ → ℝ} {r d : ℕ} {c : ℝ} (hr : r ≤ d)
    (h : Tendsto (fun u : ℝ ↦ u ^ r * D u / u ^ n) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun u : ℝ ↦ u ^ d * D u / u ^ n) (𝓝[>] 0) (𝓝 (0 ^ (d - r) * c)) := by
  have hu : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine ((hu.pow (d - r)).mul h).congr ?_
  intro u
  simp only [← mul_div_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hr]

/-- A unit leading coefficient for a determinant pencil characterizes
a projection. This conclusion is independent of the diagonalizing frame. -/
theorem projection_trace_of_det_ratio_limit {W A : Mat} {d : ℕ} (hw : W.PosDef)
    (ha : A.PosSemidef) (hle : (W - A).PosSemidef)
    (h : Tendsto (fun u : ℝ ↦ u ^ d *
      ((u • W + (1 - u) • A).det.re / W.det.re) / u ^ n) (𝓝[>] 0) (𝓝 1)) :
    let P := W⁻¹ * A
    P ^ 2 = P ∧ P.trace = (d : ℂ) := by
  obtain ⟨r,_,c,hc,_,ht,hp⟩ := exists_det_ratio_order hw ha hle
  rcases lt_trichotomy r d with hrd | rfl | hdr
  · have he := tendsto_nhds_unique (tendsto_higher_ratio_order hrd.le ht) h
    rw [zero_pow (Nat.sub_pos_of_lt hrd).ne', zero_mul] at he
    exact False.elim (zero_ne_one he)
  · exact hp (tendsto_nhds_unique ht h)
  have he := tendsto_nhds_unique (tendsto_higher_ratio_order hdr.le h) ht
  rw [zero_pow (Nat.sub_pos_of_lt hdr).ne', zero_mul] at he
  exact False.elim (hc.1.ne he)

end LeanGeometry
