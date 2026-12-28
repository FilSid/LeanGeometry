module

public import LeanGeometry.Geometry.Kahler.PrimitiveOrder
public import LeanGeometry.Geometry.Kahler.PrimitiveHorizontal

/-! # Uniform Schur bounds on compact subsets of a product chart

In product coordinates the finite rescaled metric is positive definite.
Its difference from the horizontal limit is positive semidefinite, and
its horizontal trace is bounded by the original metric on a compact set.
The trace bound is independent of the base tensor and the flow time.
-/

public section
namespace LeanGeometry.Kahler

open Filter Set KAWA Matrix Complex
open scoped Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem trace_continuousAt (w : ↥(closedForms n X)) (e : Chart n X)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (P : V → V) {z : V} (he : P z ∈ e.val.target)
    (hP : ContDiffAt ℂ 2 P z) :
    ContinuousAt (fun y ↦ let J := LinearMap.toMatrix' (fderiv ℂ P y).toLinearMap
      ((Jᴴ * metricMatrix w e (P y) * J).submatrix σ.symm σ.symm).toBlocks₁₁.trace.re) z := by
  let J := fun y ↦ LinearMap.toMatrix' (fderiv ℂ P y).toLinearMap
  let ι := fun i : Fin d ↦ σ.symm (.inl i)
  have hc : Continuous (fun p : M × M ↦
      ((p.1ᴴ * p.2 * p.1).submatrix ι ι).trace.re) := by
    have h₁ : Continuous (fun p : M × M ↦ p.1) := continuous_fst
    have h₂ : Continuous (fun p : M × M ↦ p.2) := continuous_snd
    exact Complex.continuous_re.comp ((((h₁.matrix_conjTranspose.matrix_mul h₂).matrix_mul h₁).matrix_submatrix ι ι).matrix_trace)
  have hj : ContinuousAt J z := by
    change ContinuousAt (fun y ↦ (J y : Fin n → Fin n → ℂ)) z
    have hd := (hP.fderiv_right (m := 1) (by norm_num)).continuousAt
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    have hu : ContinuousAt (fun y ↦ fderiv ℂ P y (Pi.single j 1)) z := hd.clm_apply continuousAt_const
    exact continuousAt_pi.mp hu i
  have hG : ContinuousAt (fun y ↦ metricMatrix w e (P y)) z :=
    (metricMatrix_smooth w e he).continuousAt.comp hP.continuousAt
  let G := fun y ↦ metricMatrix w e (P y)
  have ht : ContinuousAt (fun y ↦ (J y,G y)) z := hj.prodMk hG
  have h := hc.continuousAt.comp ht
  exact h

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- All pointwise block conditions in the Schur determinant estimate hold
with one uniform trace bound on each compact product chart. -/
theorem IsPositiveForm.exists_schur_bounds (hw : IsPositiveForm w)
    (Φ : Flow ℝ X) (a : ℝ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (e : Chart n X) (hm : ∀ z, z ∈ e.val.target → ∀ v : V,
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (σ : Fin n ≃ Fin d ⊕ Fin r) {K : Set V} (hK : IsCompact K) (P : V → V)
    (hP : ∀ z ∈ K, P z ∈ e.val.target ∧ ContDiffAt ℂ 2 P z ∧ Function.Injective (fderiv ℂ P z)) :
    ∃ C : ℝ, ∀ z ∈ K,
      let J := LinearMap.toMatrix' (fderiv ℂ P z).toLinearMap
      let F := rescaledMetricMatrix w Φ a e (P z)
      let A := limUnder atTop F
      ∀ β : Matrix (Fin d) (Fin d) ℂ,
        (Jᴴ * A * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0 →
        ∀ t : ℝ, 0 ≤ t →
          let T := (Jᴴ * F t * J).submatrix σ.symm σ.symm
          let H := T.toBlocks₁₁ - β
          let B := T.toBlocks₁₂
          let D := T.toBlocks₂₂
          β.PosSemidef ∧ (fromBlocks H B Bᴴ D).PosSemidef ∧ D.PosDef ∧
            (β + H).trace.re ≤ C ∧ fromBlocks (β + H) B Bᴴ D = T := by
  let R := fun z ↦ let J := LinearMap.toMatrix' (fderiv ℂ P z).toLinearMap
    ((Jᴴ * metricMatrix w e (P z) * J).submatrix σ.symm σ.symm).toBlocks₁₁.trace.re
  have hR : ContinuousOn R K := fun z hz ↦
    (trace_continuousAt w e σ P (hP z hz).1 (hP z hz).2.1).continuousWithinAt
  obtain ⟨C,hC⟩ := hK.bddAbove_image hR
  refine ⟨C,?_⟩
  intro z hz J F A β he t ht T H B D
  have hz' := (hP z hz).1
  have hJ : Function.Injective J.mulVec := by
    intro u v huv
    apply (hP z hz).2.2
    exact (LinearMap.toMatrix'_mulVec _ u).symm.trans (huv.trans (LinearMap.toMatrix'_mulVec _ v))
  have h := tendsto_rescaledMetricMatrix w Φ a e hz' (hm _ hz')
  have hp := (hw.posDef_rescaledMetricMatrix Φ hd a e hz' t).conjTranspose_mul_mul_same hJ
  have hl := (h.2.2.2.1 t).conjTranspose_mul_mul_same J
  rw [Matrix.mul_sub, Matrix.sub_mul] at hl
  obtain ⟨hb,hr,hD,hH,hfull⟩ := horizontal_residual_blocks σ
    (h.2.1.conjTranspose_mul_mul_same J) hp hl he
  refine ⟨hb,hr,hD,?_,hfull⟩
  rw [hH]
  have hu := (posSemidef_metricMatrix_sub_rescaled w Φ a e hz'
    (fun v ↦ (hm _ hz' v).1) ht).conjTranspose_mul_mul_same J
  rw [Matrix.mul_sub,Matrix.sub_mul] at hu
  have ht' := (hu.submatrix fun i : Fin d ↦ σ.symm (.inl i)).trace_nonneg
  let T₀ := (Jᴴ * metricMatrix w e (P z) * J).submatrix σ.symm σ.symm
  change 0 ≤ (T₀.toBlocks₁₁ - T.toBlocks₁₁).trace at ht'
  have hle := (Complex.nonneg_iff.mp ht').1
  rw [Matrix.trace_sub, Complex.sub_re] at hle
  exact (sub_nonneg.mp hle).trans (hC (mem_image_of_mem R hz))

end LeanGeometry.Kahler
