module

public import LeanGeometry.Bridges.Kahler.DiracNorm
public import LeanGeometry.Geometry.Kahler.DiracFirstOrder
import LeanGeometry.Bridges.Kahler.DiracVolume
import LeanGeometry.Geometry.Kahler.DiracExtension
import LeanGeometry.Geometry.Kahler.DiracLocalAdjointPair
import LeanGeometry.Geometry.Kahler.InverseMetric
import LeanGeometry.LinearAlgebra.DiracExteriorPosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Realizing a smooth chart functional by a global polyvector

Undo the chart density and the exterior metric, then extend the compactly
supported polyvector by zero. The global weighted inner product is conjugate
linear on the left, so the local bilinear coefficients are conjugated exactly once.
-/

public section
noncomputable section

namespace LeanGeometry.Kahler.PolySection

open KAWA Matrix Complex Filter LeanGeometry.Exterior MeasureTheory
open scoped ContDiff Manifold Matrix.Norms.Elementwise Topology InnerProductSpace ComplexOrder

variable {n b : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {w : ↥(closedForms n X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem pair_inverse {G : M n} (hG : G.PosDef) {r : ℝ} (hr : r ≠ 0)
    (p v : W) :
    r • (star (r⁻¹ • (lift G⁻¹ *ᵥ star p)) ⬝ᵥ lift G *ᵥ v) = p ⬝ᵥ v := by
  rw [star_smul, star_trivial, smul_dotProduct, smul_inv_smul₀ hr, star_mulVec,
    star_star, ← dotProduct_mulVec, mulVec_mulVec, ← lift_conjTranspose, hG.inv.isHermitian.eq,
    ← lift_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hG.isUnit), lift_one, one_mulVec]

private theorem polyOfGrade_dot (p : PolyIndex n b → V → ℂ) (z : V) (v : W) :
    polyOfGrade p z ⬝ᵥ v = ∑ j, p j z * v j.val := by
  rw [dotProduct, ← Fintype.sum_subtype_add_sum_subtype
    (fun J : Finset (Fin n) ↦ J.card % 2 = b)]
  have hzero (j : {J : Finset (Fin n) // ¬J.card % 2 = b}) :
      polyOfGrade p z j.val * v j.val = 0 := by
    rw [polyOfGrade_zero _ _ _ j.property, zero_mul]
  rw [Finset.sum_eq_zero (fun j _ ↦ hzero j), add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (· * v j.val) (polyOfGrade_apply _ _ _)

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)

include hw in
private theorem exists_dual_coeff (e : Chart n X) {K : Set V}
    (hK : IsCompact K) (hKU : K ⊆ e.val.target) (p : PolyIndex n b → V → ℂ)
    (hp : ∀ j, ContDiff ℝ ∞ (p j)) (hs : ∀ j, tsupport (p j) ⊆ K)
    {c : ℝ} (hc : 0 < c) :
    ∃ q : V → W, ContDiff ℝ ∞ q ∧ tsupport q ⊆ K ∧
      (∀ z (J : Finset (Fin n)), J.card % 2 ≠ b → q z J = 0) ∧
      ∀ z ∈ K, ∀ v : W, c • Real.exp (chartLogWeight w f e z) •
        (star (q z) ⬝ᵥ lift (metricMatrix w e z) *ᵥ v) = ∑ j, p j z * v j.val := by
  let r := fun z ↦ c * Real.exp (chartLogWeight w f e z)
  have hr (z : V) : r z ≠ 0 := (mul_pos hc (Real.exp_pos _)).ne'
  let G := fun z ↦ (metricMatrix w e z)⁻¹
  let q := fun z ↦ (r z)⁻¹ • (lift (G z) *ᵥ star (polyOfGrade p z))
  have hpK := tsupport_polyOfGrade_subset hK.isClosed hs
  have hqK : tsupport q ⊆ K := by
    refine closure_minimal (fun z hz ↦ ?_) hK.isClosed
    by_contra hn
    apply hz
    simp only [q, image_eq_zero_of_notMem_tsupport (mt (@hpK z) hn), star_zero,
      mulVec_zero, smul_zero]
  refine ⟨q, ?_, hqK, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ K
    · have hG : ContDiffAt ℝ ∞ G z := contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr
        fun j ↦ hw.contDiffAt_inverse_metric_entry e (hKU hz) i j
      have hstar : ContDiffAt ℝ ∞ (fun y ↦ star (polyOfGrade p y)) z :=
        contDiffAt_pi.mpr fun j ↦ conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp z
          (contDiffAt_pi.mp (contDiff_polyOfGrade hp).contDiffAt j)
      have hrc : ContDiffAt ℝ ∞ r z :=
        contDiffAt_const.mul (hw.chartLogWeight_smooth f e (hKU hz)).exp
      exact (hrc.inv (hr z)).smul (smooth_lift_mulVec hG hstar)
    · apply (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with y hy
      exact image_eq_zero_of_notMem_tsupport (mt (@hqK y) hy)
  · intro z J hJ
    simp only [q, Pi.smul_apply, mulVec, dotProduct]
    suffices h : ∀ S : Finset (Fin n), lift (G z) J S * star (polyOfGrade p z) S = 0 by
      rw [Finset.sum_eq_zero (fun S _ ↦ h S), smul_zero]
    intro S
    by_cases h : J.card = S.card
    · rw [Pi.star_apply, polyOfGrade_zero p z S (h ▸ hJ), star_zero, mul_zero]
    rw [lift_apply_of_card_ne _ h, zero_mul]
  · intro z hz v
    rw [smul_smul]
    exact (pair_inverse (hw.posDef e (hKU hz)) (hr z) (polyOfGrade p z) v).trans
      (polyOfGrade_dot p z v)

variable [T2Space X] [CompactSpace X]

/-- Every smooth compactly supported bilinear functional in one parity of a chart
is represented by a global smooth section of the same parity, against all sections. -/
theorem exists_section_of_dual
    (μ : Measure V) [μ.IsAddHaarMeasure] (e : Chart n X) {K : Set V}
    (hK : IsCompact K) (hKU : K ⊆ e.val.target) (p : PolyIndex n b → V → ℂ)
    (hp : ∀ j, ContDiff ℝ ∞ (p j)) (hs : ∀ j, tsupport (p j) ⊆ K) :
    ∃ s : ↥(grade hw f b), ∀ v : PolySection hw f,
      ⟪s.val, v⟫_ℂ = ∫ z, ∑ j, p j z * v.coeff e z j.val ∂μ := by
  obtain ⟨c, hc, hchart⟩ := hw.exists_setIntegral_weightedVolume_chart_model f μ
  obtain ⟨q, hq, hqK, hqb, hpair⟩ := exists_dual_coeff hw f e hK hKU p hp hs hc
  have hqc : HasCompactSupport q := hK.of_isClosed_subset (isClosed_tsupport _) hqK
  have hqU := hqK.trans hKU
  let s := extend hw f e q hq hqc hqU
  refine ⟨⟨s, extend_mem_grade hw f e q hq hqc hqU hqb⟩, fun v ↦ ?_⟩
  have hout (x : X) (hx : x ∉ e.val ⁻¹' K ∩ e.val.source) : s.pair v x = 0 := by
    let t := achart V x
    have htx : x ∈ t.val.source := mem_chart_source _ _
    have he : t.val.symm (t.val x) ∉ e.val.source ∨
        e.val (t.val.symm (t.val x)) ∉ tsupport q := by
      rw [t.val.left_inv htx]
      exact or_iff_not_imp_left.mpr fun h hy ↦ hx ⟨hqK hy, not_not.mp h⟩
    have h0 : s.coeff t (t.val x) = 0 :=
      extend_coeff_eq_zero hw f e q hq hqc hqU t (t.val.map_source htx) he
    change star (s.coeff t (t.val x)) ⬝ᵥ _ = 0
    rw [h0, star_zero, zero_dotProduct]
  have hpout (z : V) (hz : z ∉ K) : ∑ j, p j z * v.coeff e z j.val = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [image_eq_zero_of_notMem_tsupport (mt (@hs j z) hz), zero_mul]
  change ⟪s, v⟫_ℂ = _
  rw [inner_eq_integral, ← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    (hchart e hK.measurableSet hKU (s.pair_continuous v).stronglyMeasurable).1,
    ← integral_smul, ← setIntegral_eq_integral_of_forall_compl_eq_zero hpout]
  refine setIntegral_congr_fun hK.measurableSet fun z hz ↦ ?_
  have hse : s.coeff e = q := extend_coeff hw f e q hq hqc hqU
  simp only [pair_chart s v e (hKU hz), hse]
  exact hpair z hz (v.coeff e z)

end LeanGeometry.Kahler.PolySection
