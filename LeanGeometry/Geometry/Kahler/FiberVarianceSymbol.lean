module

public import LeanGeometry.Geometry.Kahler.InverseMetric
public import LeanGeometry.Geometry.Kahler.FiberVarianceCoordinates
import LeanGeometry.Geometry.Kahler.LeviCoefficients
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! # Real directional coefficients of the weighted fiber Laplacian

The complex trace splits into pairs of real directional squares.
The first-order term uses real and imaginary coordinate directions,
with smooth real weights for both components of each complex coefficient.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff Manifold RealInnerProductSpace Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "q" => euclideanModelEquiv n
local notation "Idx" => (Fin n × Fin n × Fin 4)
local notation "Second" => (Idx × Bool)
local notation "First" => (Fin n × Bool)
local notation "Drift" => (First × Bool)

private theorem second_comp_model (η : E → ℝ) (hη : ContDiff ℝ ∞ η)
    (x : E) (v : V) :
    fderiv ℝ (fderiv ℝ (η ∘ q)) ((euclideanModelEquiv n).symm x) v v =
      fderiv ℝ (fun y ↦ fderiv ℝ η y (q v)) x (q v) := by
  have he : (fun y ↦ fderiv ℝ (η ∘ q) y v) =
      (fun y ↦ fderiv ℝ η y (q v)) ∘ q := by
    funext y
    rw [(euclideanModelEquiv n).comp_right_fderiv, ContinuousLinearMap.comp_apply]
    rfl
  have hd := ((hη.comp (euclideanModelEquiv n).contDiff).fderiv_right (m := 1) (by simp)).differentiable
    (by simp) ((euclideanModelEquiv n).symm x)
  have hsecond : fderiv ℝ (fun y ↦ fderiv ℝ (η ∘ q) y v)
      ((euclideanModelEquiv n).symm x) v =
      fderiv ℝ (fderiv ℝ (η ∘ q)) ((euclideanModelEquiv n).symm x) v v := by
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const v ((euclideanModelEquiv n).symm x))).fderiv]
    simp
  rw [← hsecond, he, (euclideanModelEquiv n).comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]


private theorem trace_real {A B : M} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace.re : ℂ) = (A * B).trace := by
  refine Complex.ext (ofReal_re _) (Complex.conj_eq_iff_im.mp ?_).symm
  rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]

private theorem trace_real_test (A : M) (hA : A.IsHermitian)
    (η : E → ℝ) (hη : ContDiff ℝ ∞ η) (x : E)
    (v : Idx → V) (c : Idx → ℝ)
    (ht : ∀ B : M, B.IsHermitian →
      (∑ i, c i * (star (v i) ⬝ᵥ (B *ᵥ v i)).re) = (A * B).trace.re) :
    (A * complexLeviMatrix (ofRealCLM ∘ η ∘ q) ((euclideanModelEquiv n).symm x)).trace =
      ((∑ i, c i * ((fderiv ℝ (fun y ↦ fderiv ℝ η y (q (v i))) x (q (v i)) +
        fderiv ℝ (fun y ↦ fderiv ℝ η y (I • q (v i))) x (I • q (v i))) / 4) : ℝ) : ℂ) := by
  let φ := η ∘ q
  let B := leviMatrix (fderiv ℝ (fderiv ℝ φ) ((euclideanModelEquiv n).symm x))
  have hφ : ContDiffAt ℝ ∞ φ ((euclideanModelEquiv n).symm x) := (hη.comp (euclideanModelEquiv n).contDiff).contDiffAt
  have hB : B.IsHermitian := isHermitian_leviMatrix (hφ.of_le (by simp))
  rw [complexLeviMatrix_ofReal hφ, ← trace_real hA hB, ← ht B hB]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show star (v i) ⬝ᵥ (B *ᵥ v i) =
    leviValue (fderiv ℝ (fderiv ℝ φ) ((euclideanModelEquiv n).symm x)) (v i) (v i) from dotProduct_leviMatrix _ _ _]
  change c i * ((_ + _) / 4) = _
  rw [second_comp_model η hη x (v i), second_comp_model η hη x (I • v i)]
  rfl

private noncomputable def coordinateDirection (j : First) : V :=
  if j.2 then I • Pi.single j.1 1 else Pi.single j.1 1

private noncomputable def driftCoefficient (A : M) (D : V →L[ℝ] ℝ) (j : First) : ℂ :=
  (if j.2 then I else 1) * (holomorphicPart D (A *ᵥ Pi.single j.1 1) / 2)

private theorem drift_real_test (A : M) (D : V →L[ℝ] ℝ)
    (η : E → ℝ) (hη : ContDiff ℝ ∞ η) (x : E) :
    holomorphicPart D (A *ᵥ barCoeffs (ofRealCLM ∘ η ∘ q) ((euclideanModelEquiv n).symm x)) =
      ∑ j : First, driftCoefficient A D j * (fderiv ℝ η x (q (coordinateDirection j)) : ℂ) := by
  let ψ : V → ℂ := ofRealCLM ∘ η ∘ q
  have hψ (v : V) : fderiv ℝ ψ ((euclideanModelEquiv n).symm x) v = (fderiv ℝ η x (q v) : ℂ) := by
    rw [show ψ = (ofRealCLM ∘ η) ∘ q from rfl, (euclideanModelEquiv n).comp_right_fderiv,
      ContinuousLinearMap.comp_apply, (euclideanModelEquiv n).apply_symm_apply, (ofRealCLM.hasFDerivAt.comp x (hη.differentiable (by simp) x).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
    rfl
  have hbase (u : V) : ∑ i, u i • (Pi.single i 1 : V) = u := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℂ (Fin n)).sum_repr u
  rw [← hbase (barCoeffs ψ ((euclideanModelEquiv n).symm x)), Matrix.mulVec_sum, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_smul, map_smul, Fintype.sum_bool]
  simp only [smul_eq_mul, barCoeffs, wirtingerBar, hψ, coordinateDirection, driftCoefficient,
    Bool.false_eq_true, ite_false, ite_true, one_mul]
  ring

private theorem finite_cutoff {U : Opens E} {x : E} (hx : x ∈ U)
    (b : Drift → E → ℝ) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U) :
    ∃ (W : Opens E) (c : Drift → E → ℝ), x ∈ W ∧ W ≤ U ∧
      (∀ i, ContDiff ℝ ∞ (c i)) ∧ ∀ i, EqOn (c i) (b i) W := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hx)
  let bump : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let W : Opens E := ⟨ball x (r / 2), isOpen_ball⟩
  refine ⟨W, fun i y ↦ bump y * b i y, mem_ball_self (half_pos hr),
    fun _ hy ↦ hs (ball_subset_closedBall (ball_subset_ball (half_lt_self hr).le hy)), ?_, ?_⟩
  · intro i
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ U
    · exact bump.contDiff.contDiffAt.mul ((hb i).contDiffAt (U.isOpen.mem_nhds hy))
    have hd : r < dist y x := lt_of_not_ge (fun h ↦ hy (hs (mem_closedBall.mpr h)))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [isOpen_lt continuous_const (continuous_id.dist continuous_const) |>.eventually_mem hd]
      with z hz
    exact (congrArg (· * b i z) (bump.zero_of_le_dist hz.le)).trans (zero_mul _)
  · intro i y hy
    change bump y * b i y = b i y
    rw [bump.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]

private theorem smooth_drift {U : Opens E} {A : E → M} {L : V → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ A y i j) U)
    (hL : ∀ y ∈ U, ContDiffAt ℝ ∞ L ((euclideanModelEquiv n).symm y)) (j : First) :
    ContDiffOn ℝ ∞ (fun y ↦ driftCoefficient (A y) (fderiv ℝ L ((euclideanModelEquiv n).symm y)) j) U := by
  have hvec : ContDiffOn ℝ ∞ (fun y ↦ A y *ᵥ (Pi.single j.1 1 : V)) U := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hA i j.1
  intro y hy
  have hD := ((hL y hy).fderiv_right (m := ∞) (by simp)).comp y (euclideanModelEquiv n).symm.contDiff.contDiffAt
  have hZ := hvec.contDiffAt (U.isOpen.mem_nhds hy)
  have hr := (hD.clm_apply hZ).div_const (2 : ℝ)
  have hi := ((hD.clm_apply (hZ.const_smul I)).div_const (2 : ℝ)).neg
  have hC := (ofRealCLM.contDiff.contDiffAt.comp y hr).add
    ((ofRealCLM.contDiff.contDiffAt.comp y hi).const_smul I)
  have he : (fun y ↦ holomorphicPart (fderiv ℝ L ((euclideanModelEquiv n).symm y)) (A y *ᵥ Pi.single j.1 1)) =
      fun y ↦ ((fderiv ℝ L ((euclideanModelEquiv n).symm y) (A y *ᵥ Pi.single j.1 1) / 2 : ℝ) : ℂ) +
        I • ((-(fderiv ℝ L ((euclideanModelEquiv n).symm y) (I • (A y *ᵥ Pi.single j.1 1)) / 2) : ℝ) : ℂ) := by
    funext z
    apply Complex.ext <;>
      simp [holomorphicPart, smul_eq_mul, neg_div]
  exact ((contDiffAt_const.mul ((he ▸ hC).div_const (2 : ℂ)))).contDiffWithinAt

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {ω₀ : ↥(closedForms n X)}

/-- The coordinate expression for the weighted fiber Laplacian on a real Euclidean test. -/
@[expose] noncomputable def IsPositiveForm.chartFiberLaplacian
    (hw : IsPositiveForm ω₀) (Ω : PositiveVolume n X) (e : Chart n X) (η : E → ℝ) (x : E) : ℂ :=
  let z := (euclideanModelEquiv n).symm x
  let φ := ofRealCLM ∘ η ∘ q
  let A := (metricMatrix ω₀ e z)⁻¹
  Neg.neg ((A * complexLeviMatrix φ z).trace +
    holomorphicPart (fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) z)
      (A *ᵥ barCoeffs φ z))

/-- In a neighborhood of a chart point, the negative of the weighted fiber Laplacian
on real functions has real second-order coefficients and complex first-order coefficients.
The former give an elliptic symbol and all weights can be taken globally smooth. -/
theorem IsPositiveForm.exists_fiberLaplacian_directional_coefficients
    (hw : IsPositiveForm ω₀) (Ω : PositiveVolume n X) (e : Chart n X)
    {p : E} (hp : p ∈ potentialDomain e ⊤) :
    ∃ (W : Opens E) (v : Second → E) (a : Second → E → ℝ)
        (w : Drift → E) (b : Drift → E → ℝ) (d : Drift → ℂ),
      p ∈ W ∧ W ≤ potentialDomain e ⊤ ∧ (∀ i, ContDiff ℝ ∞ (a i)) ∧
        (∀ j, ContDiff ℝ ∞ (b j)) ∧
        (∀ x ∈ W, ∀ ξ : E, ξ ≠ 0 → 0 < ∑ i, a i x * ⟪v i, ξ⟫ ^ 2) ∧
        ∀ (η : E → ℝ), ContDiff ℝ ∞ η → ∀ x ∈ W,
          -hw.chartFiberLaplacian Ω e η x =
            ((∑ i, a i x * fderiv ℝ (fun y ↦ fderiv ℝ η y (v i)) x (v i) : ℝ) : ℂ) +
              ∑ j, d j * ((b j x * fderiv ℝ η x (w j) : ℝ) : ℂ) := by
  let U := potentialDomain e ⊤
  let A := fun x ↦ (metricMatrix ω₀ e ((euclideanModelEquiv n).symm x))⁻¹
  let L := volumeLogRatio Ω hw.volume ∘ e.val.symm
  obtain ⟨hA, hpos⟩ := hw.contDiffOn_inverse_metric e
  obtain ⟨W₀, v, c, hp₀, hW₀, hc, hv⟩ := exists_levi_coefficients A hA hpos hp
  let K (j : First) (x : E) := driftCoefficient (A x) (fderiv ℝ L ((euclideanModelEquiv n).symm x)) j
  let B (j : Drift) (x : E) := if j.2 then (K j.1 x).im else (K j.1 x).re
  have hK (j : First) : ContDiffOn ℝ ∞ (K j) U :=
    smooth_drift hA (fun _ hy ↦ smooth_in_chart (volumeLogRatio Ω hw.volume) e hy.1) j
  have hB (j : Drift) : ContDiffOn ℝ ∞ (B j) W₀ := by
    rcases j with ⟨j, j'⟩
    cases j' with
    | false => exact reCLM.contDiff.comp_contDiffOn ((hK j).mono hW₀)
    | true => exact imCLM.contDiff.comp_contDiffOn ((hK j).mono hW₀)
  obtain ⟨W, b, hpW, hW, hb, hbK⟩ := finite_cutoff hp₀ B hB
  let v' (i : Second) : E := if i.2 then q (v i.1) else I • q (v i.1)
  let a (i : Second) (x : E) := c i.1 x / 4
  let w (j : Drift) : E := q (coordinateDirection j.1)
  let d (j : Drift) : ℂ := if j.2 then I else 1
  refine ⟨W, v', a, w, b, d, hpW, hW.trans hW₀, fun i ↦ (hc i.1).div_const _, hb, ?_, ?_⟩
  · intro x hx ξ hξ
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, a, v', Bool.false_eq_true, ite_false, ite_true]
    have he (i : Idx) (s t : ℝ) : c i x / 4 * s + c i x / 4 * t =
        c i x * (s + t) / 4 := by ring
    simp_rw [he, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_pos ((hv x (hW hx)).2 ξ hξ) (by norm_num)
  · intro η hη x hx
    simp only [chartFiberLaplacian, neg_neg]
    rw [trace_real_test (A x) (hpos x (hW₀ (hW hx))).isHermitian η hη x v (fun i ↦ c i x)
      (hv x (hW hx)).1, drift_real_test (A x) (fderiv ℝ L ((euclideanModelEquiv n).symm x)) η hη x]
    congr 1
    · apply congrArg Complex.ofReal
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fintype.sum_bool, a, v', Bool.false_eq_true, ite_false, ite_true]
      ring
    · change (∑ j : First, K j x * (fderiv ℝ η x (q (coordinateDirection j)) : ℂ)) = _
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_bool, hbK (j, false) hx, hbK (j, true) hx]
      simp only [B, d, w, Bool.false_eq_true, ite_false, ite_true, one_mul, ofReal_mul]
      nth_rw 1 [← re_add_im (K j x)]
      ring

end LeanGeometry.Kahler
