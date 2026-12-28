module

public import LeanGeometry.Geometry.Kahler.FlowPairing
public import LeanGeometry.Geometry.Kahler.MetricDensity
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Instances.Matrix
import LeanGeometry.Geometry.Kahler.RescaledPotential
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Matrix limits of the rescaled forms in holomorphic charts

Polarization turns convergence on complex lines into convergence of
the full Hermitian matrix at each point. The limit is bounded above
by every rescaled form, including the initial metric.
-/

public section
namespace LeanGeometry.Kahler

open Filter Set KAWA Matrix Complex
open scoped Topology Manifold ContDiff ComplexOrder

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem polarize {A : Mat} (hA : A.IsHermitian) (u v : V) :
    let Q (x : V) := 2 * (star x ⬝ᵥ (A *ᵥ x)).re
    (Q (u + v) - Q u - Q v) / 4 = (star u ⬝ᵥ (A *ᵥ v)).re := by
  intro Q
  unfold Q
  rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    ← star_hermitian_pairing hA u v, Complex.star_def,add_re,add_re,add_re,conj_re]
  ring

private theorem tendsto_matrix_of_diagonal (M : ℝ → Mat) (hM : ∀ t, (M t).IsHermitian)
    (h : ∀ v : V, ∃ c : ℝ, Tendsto (fun t ↦ 2 * (star v ⬝ᵥ (M t *ᵥ v)).re) atTop (𝓝 c)) :
    ∃ A : Mat, Tendsto M atTop (𝓝 A) := by
  choose c hc using h
  let L (u v : V) := (c (u + v) - c u - c v) / 4
  have hr (u v : V) : Tendsto (fun t ↦ (star u ⬝ᵥ (M t *ᵥ v)).re) atTop (𝓝 (L u v)) :=
    ((((hc (u + v)).sub (hc u)).sub (hc v)).div_const 4).congr fun t ↦ polarize (hM t) u v
  have hi (u v : V) : Tendsto (fun t ↦ (star u ⬝ᵥ (M t *ᵥ v)).im) atTop (𝓝 (-L u (I • v))) := by
    simpa only [mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_re, neg_neg] using
      (hr u (I • v)).neg
  let B (u v : V) := (L u v : ℂ) + ((-L u (I • v) : ℝ) : ℂ) * I
  have hB (u v : V) : Tendsto (fun t ↦ star u ⬝ᵥ (M t *ᵥ v)) atTop (𝓝 (B u v)) :=
    ((hr u v).ofReal.add ((hi u v).ofReal.mul_const I)).congr fun _ ↦ re_add_im _
  let A : Mat := Matrix.of fun i j ↦ B (Pi.single i 1) (Pi.single j 1)
  refine ⟨A,?_⟩
  change Tendsto (fun t i j ↦ M t i j) atTop (𝓝 (fun i j ↦ A i j))
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simpa only [A,Matrix.of_apply,Pi.star_single,star_one,single_dotProduct,one_mul,
    mulVec_single_one, Matrix.col_apply] using hB (Pi.single i 1) (Pi.single j 1)

private theorem nonneg_matrix {A : Mat} (hA : A.IsHermitian)
    (h : ∀ v : V, 0 ≤ 2 * (star v ⬝ᵥ (A *ᵥ v)).re) : A.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hA fun v ↦ ?_
  exact Complex.nonneg_iff.mpr ⟨(mul_nonneg_iff_of_pos_left zero_lt_two).mp (h v),
    (Complex.conj_eq_iff_im.mp (star_hermitian_pairing hA v v)).symm⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- The matrix of the rescaled pullback in the original source chart,
computed using the preferred chart at the image. -/
@[expose] noncomputable def rescaledMetricMatrix (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (a : ℝ) (e : Chart n X) (z : V) (t : ℝ) : Mat :=
  let q := achart V (Φ t (e.val.symm z))
  let F := q.val ∘ Φ t ∘ e.val.symm
  let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
  Real.exp (-2 * a * t) • (Jᴴ * metricMatrix w q (F z) * J)

/-- The matrix recovers the rescaled pairing on every vector pair. -/
theorem rescaledMetricMatrix_eval (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (a : ℝ) (e : Chart n X) (z : V) (t : ℝ) :
    (rescaledMetricMatrix w Φ a e z t).IsHermitian ∧ ∀ u v : V,
      Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z u v =
        2 * (star u ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).im := by
  let q := achart V (Φ t (e.val.symm z))
  let F := q.val ∘ Φ t ∘ e.val.symm
  let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
  have hJ : ∀ v : V, J *ᵥ v = fderiv ℂ F z v := LinearMap.toMatrix'_mulVec _
  have hq : Φ t (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
  have hy : F z ∈ q.val.target := q.val.map_source hq
  let r := Real.exp (-2 * a * t)
  change (r • (Jᴴ * metricMatrix w q (F z) * J)).IsHermitian ∧ _
  refine ⟨(isHermitian_conjTranspose_mul_mul _ (metricMatrix_isHermitian w q hy)).smul
    (IsSelfAdjoint.all r),?_⟩
  intro u v
  change r * w.val q (F z) ![fderiv ℂ F z u,fderiv ℂ F z v] =
    2 * (star u ⬝ᵥ ((r • (Jᴴ * metricMatrix w q (F z) * J)) *ᵥ v)).im
  rw [metricMatrix_eval w q hy, smul_mulVec, dotProduct_smul, Complex.real_smul,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star u) Jᴴ,
    ← star_mulVec, hJ, hJ]
  ring

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- At each valid chart point the matrix converges to a positive
semidefinite Hermitian form below every rescaled metric. Its complex
line evaluations are exactly the infima of the original line tests. -/
theorem tendsto_rescaledMetricMatrix (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (a : ℝ) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hm : ∀ v : V,
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t) :
    let M := rescaledMetricMatrix w Φ a e z
    let A := limUnder atTop M
    Tendsto M atTop (𝓝 A) ∧ A.PosSemidef ∧ (metricMatrix w e z - A).PosSemidef ∧
      (∀ t, (M t - A).PosSemidef) ∧
      (∀ u v, Tendsto (fun t ↦ Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z u v)
        atTop (𝓝 (2 * (star u ⬝ᵥ (A *ᵥ v)).im))) ∧
      ∀ v, (⨅ t, Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (I • v)) =
        2 * (star v ⬝ᵥ (A *ᵥ v)).re := by
  intro M A
  let H (v : V) (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (I • v)
  have hl (v : V) : Tendsto (H v) atTop (𝓝 (⨅ t, H v t)) := by
    refine tendsto_atTop_ciInf (hm v).1 ⟨0,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (hm v).2 t
  have he (v : V) (t : ℝ) : H v t = 2 * (star v ⬝ᵥ (M t *ᵥ v)).re := by
    unfold H M
    rw [(rescaledMetricMatrix_eval w Φ a e z t).2,mulVec_smul,dotProduct_smul,
      smul_eq_mul,I_mul_im]
  have ht : Tendsto M atTop (𝓝 A) := tendsto_nhds_limUnder (tendsto_matrix_of_diagonal M
    (fun t ↦ (rescaledMetricMatrix_eval w Φ a e z t).1) (fun v ↦ ⟨_,(hl v).congr (he v)⟩))
  have ha : A.IsHermitian := Matrix.isClosed_setOfPred_isHermitian.mem_of_tendsto ht
    (Eventually.of_forall fun t ↦ (rescaledMetricMatrix_eval w Φ a e z t).1)
  have hp (u v : V) : Tendsto (fun t ↦ Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z u v)
      atTop (𝓝 (2 * (star u ⬝ᵥ (A *ᵥ v)).im)) := by
    have hc : Continuous (fun B : Mat ↦ 2 * (star u ⬝ᵥ (B *ᵥ v)).im) := by fun_prop
    exact (hc.continuousAt.tendsto.comp ht).congr fun t ↦
      ((rescaledMetricMatrix_eval w Φ a e z t).2 u v).symm
  have hA (v : V) : (⨅ t, H v t) = 2 * (star v ⬝ᵥ (A *ᵥ v)).re := by
    have h := hp v (I • v)
    rw [mulVec_smul,dotProduct_smul,smul_eq_mul,I_mul_im] at h
    exact tendsto_nhds_unique (hl v) h
  refine ⟨ht,nonneg_matrix ha ?_,nonneg_matrix ((metricMatrix_isHermitian w e hz).sub ha) ?_,
    ?_,hp,hA⟩
  · intro v
    rw [← hA]
    exact le_ciInf (hm v).2
  · intro v
    have h : (⨅ t, H v t) ≤ H v 0 := (hm v).1.le_of_tendsto (hl v) 0
    simp only [H,mul_zero,Real.exp_zero,one_mul,pullbackPairing_zero w Φ e hz,
      metricMatrix_eval w e hz,mulVec_smul,dotProduct_smul,smul_eq_mul,I_mul_im] at h
    rw [sub_mulVec, dotProduct_sub, sub_re, mul_sub, ← hA]
    exact sub_nonneg.mpr h
  intro t
  refine nonneg_matrix (((rescaledMetricMatrix_eval w Φ a e z t).1).sub ha) fun v ↦ ?_
  rw [sub_mulVec, dotProduct_sub, sub_re, mul_sub, ← hA, ← he]
  exact sub_nonneg.mpr ((hm v).1.le_of_tendsto (hl v) t)

end LeanGeometry.Kahler
