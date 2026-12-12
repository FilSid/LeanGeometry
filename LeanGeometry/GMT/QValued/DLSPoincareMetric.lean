module

public import LeanGeometry.GMT.QValued.Sobolev
import LeanGeometry.GMT.QValued.DLSEmbedding
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Transfer of scalar Poincaré inequalities to the Q-valued target

De Lellis–Spadaro, Propositions 2.12 and 4.9. We take a nearest point in
Almgren's closed image to the vector of scalar centers, as in (2.13).
The argument applies to any source measure and does not need a linear
choice of the centers.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Metric Set Filter
open scoped NNReal ENNReal
attribute [local instance] matchingMetric

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} {q : ℝ≥0∞}

private theorem lp_bound_by_finite_sum {N : ℕ} {u : M → ℝ} {e : Fin N → M → ℝ}
    {B R : ℝ} (hq : 1 ≤ q) (hR : 0 ≤ R) (hu : AEStronglyMeasurable u μ)
    (he : ∀ i, MemLp (e i) q μ) (hB : ∀ i, (eLpNorm (e i) q μ).toReal ≤ B)
    (hle : ∀ x, ‖u x‖ ≤ R * ∑ i, ‖e i x‖) :
    MemLp u q μ ∧ (eLpNorm u q μ).toReal ≤ R * N * B := by
  let v (i : Fin N) (x : M) := ‖e i x‖
  have htop (i : Fin N) (_ : i ∈ Finset.univ) := (he i).norm.eLpNorm_ne_top
  have hbound : eLpNorm u q μ ≤ ‖R‖ₑ * ∑ i, eLpNorm (v i) q μ := by
    refine (eLpNorm_mono_ae (g := R • ∑ i, v i) hu (Eventually.of_forall (fun x => ?_))).trans ?_
    · rw [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Real.norm_of_nonneg
        (mul_nonneg hR (Finset.sum_nonneg fun _ _ => norm_nonneg _))]
      exact hle x
    · rw [eLpNorm_const_smul]
      exact mul_le_mul_right (eLpNorm_sum_le hq) _
  have ht : ‖R‖ₑ * ∑ i, eLpNorm (v i) q μ ≠ ∞ := ENNReal.mul_ne_top eNorm_ne_top
    (ENNReal.sum_ne_top.mpr htop)
  refine ⟨hbound.trans_lt (lt_top_iff_ne_top.mpr ht),(ENNReal.toReal_mono ht hbound).trans ?_⟩
  rw [ENNReal.toReal_mul,toReal_eNorm,Real.norm_of_nonneg hR,ENNReal.toReal_sum htop,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hR
  suffices ∑ i, (eLpNorm (v i) q μ).toReal ≤ ∑ _ : Fin N, B by simpa [v] using this
  exact Finset.sum_le_sum fun i _ => by
    simpa only [v,eLpNorm_norm _ (he i).aestronglyMeasurable] using hB i

/-- If all real 1-Lipschitz probes have an Lᵠ center estimate with the same
bound B, then one can take a single Q-valued center, at the cost of a
factor depending only on Q and the target dimension. -/
theorem dls_poincare_of_lipschitz_tests (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : Type*} [MeasurableSpace M] (μ : Measure M) (q : ℝ≥0∞), 1 ≤ q →
      ∀ (f : M → Sym (Source n) Q) (B : ℝ),
      (∀ T, AEStronglyMeasurable (fun x => matchingDist (f x) T) μ) →
      (∀ φ : Sym (Source n) Q → ℝ, LipschitzWith 1 φ → ∃ c : ℝ,
        MemLp (fun x => φ (f x) - c) q μ ∧
        (eLpNorm (fun x => φ (f x) - c) q μ).toReal ≤ B) →
      ∃ T, MemLp (fun x => matchingDist (f x) T) q μ ∧
        (eLpNorm (fun x => matchingDist (f x) T) q μ).toReal ≤ C * B := by
  obtain ⟨N,K,hK,ξ,_,hξ,hinv⟩ := almgren_bilipschitz_embedding Q n
  let : ProperSpace (Sym (Source n) Q) := matching_properSpace
  have hξ' : AntilipschitzWith ⟨K,hK.le⟩ ξ := AntilipschitzWith.of_le_mul_dist hinv
  have hclosed := hξ'.isClosed_range hξ.uniformContinuous
  refine ⟨(K * 2) * N,by positivity,?_⟩
  intro M _ μ q hq f B hm hp
  have hcoord (i : Fin N) : LipschitzWith 1 (fun t => ξ t i) :=
    LipschitzWith.of_dist_le_mul fun s t =>
      (PiLp.dist_apply_le (ξ s) (ξ t) i).trans (hξ.dist_le_mul s t)
  choose c he hB using fun i => hp _ (hcoord i)
  let z : Source N := WithLp.toLp 2 c
  obtain ⟨_,⟨T,rfl⟩,hT⟩ := hclosed.exists_infDist_eq_dist
    ⟨ξ (Sym.replicate Q 0),mem_range_self _⟩ z
  refine ⟨T,lp_bound_by_finite_sum hq (by positivity) (hm T) he hB (fun x => ?_)⟩
  have hd : dist z (ξ T) ≤ dist (ξ (f x)) z := by
    rw [← hT,dist_comm]
    exact infDist_le_dist_of_mem (mem_range_self _)
  have hs : dist (ξ (f x)) z ≤ ∑ i, ‖ξ (f x) i - c i‖ := by
    rw [dist_eq_norm,EuclideanSpace.norm_eq]
    exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg (fun _ _ => norm_nonneg _),
      Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)⟩
  rw [Real.norm_of_nonneg (show 0 ≤ matchingDist (f x) T from (show 0 ≤ dist (f x) T from dist_nonneg)),mul_assoc,two_mul]
  exact (hinv _ _).trans (mul_le_mul_of_nonneg_left ((dist_triangle _ z _).trans
    (add_le_add hs (hd.trans hs))) hK.le)

end LeanGeometry.QValued
