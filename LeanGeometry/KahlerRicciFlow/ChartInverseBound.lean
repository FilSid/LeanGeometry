module

public import LeanGeometry.KahlerRicciFlow.CalabiDerivative
import all LeanGeometry.KahlerRicciFlow.CalabiDerivative
import LeanGeometry.Geometry.Kahler.ChartNorm

/-!
# Metric and inverse metric bounds in a compact subchart

For Tosatti's KAWA Theorem 3.11, (3.27) gives a single bound for both
matrices. Test the lower comparison on normalized columns of the inverse
matrix. The reference lower bound comes from compactness of the product
of the family of reference matrices with the unit sphere.
-/

public section
namespace KAWA
open Matrix Complex Set
open scoped Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => (Fin n → ℂ)

private theorem inv_norm_of_sphere_lower {G : Mat} (hG : G.PosDef)
    {c : ℝ} (hc : 0 < c) (h : ∀ v : V, ‖v‖ = 1 → c ≤ (star v ⬝ᵥ (G *ᵥ v)).re) :
    ‖G⁻¹‖ ≤ c⁻¹ := by
  refine (Matrix.norm_le_iff (inv_nonneg.mpr hc.le)).mpr fun i j ↦ ?_
  let u := G⁻¹ *ᵥ Pi.single j 1
  have hu : G *ᵥ u = Pi.single j 1 := by
    rw [show u = G⁻¹ *ᵥ Pi.single j 1 from rfl, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'), one_mulVec]
  have he : G⁻¹ i j = u i := by simp only [u, mulVec_single_one, col_apply]
  rw [he]
  refine (norm_le_pi_norm u i).trans ?_
  by_cases h0 : u = 0
  · rw [h0, norm_zero]
    exact inv_nonneg.mpr hc.le
  let d := ‖u‖⁻¹ • u
  have hd : ‖d‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) h0
  have ht := h d hd
  have hg : G *ᵥ d = ‖u‖⁻¹ • (Pi.single j 1 : V) := by
    rw [show d = ‖u‖⁻¹ • u from rfl, mulVec_smul, hu]
  rw [hg, dotProduct_smul, dotProduct_single, mul_one, Complex.smul_re, smul_eq_mul] at ht
  have hle : ((star d) j).re ≤ 1 := by
    rw [Pi.star_apply]
    exact (Complex.re_le_norm _).trans (by rw [norm_star]; exact (norm_le_pi_norm _ _).trans hd.le)
  have hb : c ≤ ‖u‖⁻¹ :=
    ht.trans (mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg _)) hle)
  simpa using inv_anti₀ hc hb

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}

/-- One constant on a compact subchart controls all entries of both matrices.
Only the comparison at the evaluation point is required. -/
theorem exists_metric_inverse_bound (hb : IsKahler b) (e : Chart n X)
    {K : Set V} (hK : IsCompact K) (hs : K ⊆ e.val.target) {N : ℝ} (hN : 0 < N) :
    ∃ M : ℝ, 0 < M ∧ ∀ g : ↥(closedForms n X), IsKahler g → ∀ z ∈ K,
      (∀ v : V, N⁻¹ * b.val e z ![v, I • v] ≤ g.val e z ![v, I • v] ∧
        g.val e z ![v, I • v] ≤ N * b.val e z ![v, I • v]) →
      ‖metricMatrix g e z‖ ≤ M ∧ ‖(metricMatrix g e z)⁻¹‖ ≤ M := by
  have hb' : ContinuousOn (b.val e) K :=
    fun z hz ↦ (b.property.2.1 e z (hs hz)).1.continuousAt.continuousWithinAt
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn hb'
  have hg : ContinuousOn (metricMatrix b e) K :=
    fun z hz ↦ (metricMatrix_smooth b e (hs hz)).continuousAt.continuousWithinAt
  let f := fun p : Mat × V ↦ (star p.2 ⬝ᵥ (p.1 *ᵥ p.2)).re
  have hf : Continuous f := Complex.continuous_re.comp
    (continuous_snd.star.dotProduct (continuous_fst.matrix_mulVec continuous_snd))
  have hd := (hK.image_of_continuousOn hg).prod (isCompact_sphere (0 : V) 1)
  obtain ⟨c,hc,hc'⟩ := hd.exists_forall_le' hf.continuousOn (a := 0) (by
    rintro ⟨B,v⟩ ⟨⟨z,hz,rfl⟩,hv⟩
    have hne : v ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hv).trans_ne one_ne_zero)
    exact (Complex.pos_iff.mp ((metricMatrix_posDef hb e (hs hz)).dotProduct_mulVec_pos hne)).1)
  refine ⟨max (N * L) (N⁻¹ * c)⁻¹, lt_max_of_lt_right (by positivity), ?_⟩
  intro g hp z hz h
  refine ⟨le_max_of_le_left ?_,le_max_of_le_right ?_⟩
  · exact (matrix_bound g e z).trans
      ((chartNorm_le_of_metric_upper hp e (hs hz) hN (fun v ↦ (h v).2)).trans
        (mul_le_mul_of_nonneg_left (hL z hz) hN.le))
  · refine inv_norm_of_sphere_lower (metricMatrix_posDef hp e (hs hz)) (by positivity) ?_
    intro v hv
    have hle := (h v).1
    rw [metricMatrix_eval b e (hs hz), metricMatrix_eval g e (hs hz),
      mulVec_smul, mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, I_mul_im, I_mul_im, mul_left_comm _ 2] at hle
    have hmin := hc' (metricMatrix b e z,v)
      ⟨⟨z,hz,rfl⟩,mem_sphere_zero_iff_norm.mpr hv⟩
    exact (mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr hN.le)).trans
      ((mul_le_mul_iff_right₀ zero_lt_two).mp hle)

end KAWA
