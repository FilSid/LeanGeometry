module

public import LeanGeometry.GMT.QValued.DLSRateGap

/-! # Orthogonal decomposition of a vector-valued Sobolev loop -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Metric Filter Set
open scoped Topology NNReal ComplexConjugate

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "μ" => volume.restrict 𝓘

private theorem period_pos : 0 < 𝓛 := by positivity

variable {n : ℕ} {a b : ℝ} {f : ℝ → Source n}

theorem dlsLoopSq_coords (hf : MemLp f 2 μ) :
    dlsLoopSq f = ∑ i : Fin n, dlsLoopSq (fun t => f t i) := by
  simp only [dlsLoopSq,PiLp.norm_sq_eq_of_L2]
  refine integral_finsetSum _ fun i _ => ?_
  have hm := hf.continuousLinearMap_comp (EuclideanSpace.proj i : Source n →L[ℝ] ℝ)
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm

private theorem deriv_coord (hf : AbsolutelyContinuousOnInterval f 0 𝓛) (i : Fin n) :
    deriv (fun t => f t i) =ᵐ[μ] (fun t => deriv f t i) := by
  let e : Source n →L[ℝ] ℝ := EuclideanSpace.proj i
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae hf.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht ht'
  exact (e.hasFDerivAt.comp_hasDerivAt t
    (ht' (by rw [uIcc_of_le period_pos.le]; exact ht)).hasDerivAt).deriv

theorem dlsLoopSq_deriv_coords (hf : AbsolutelyContinuousOnInterval f 0 𝓛)
    (hd : MemLp (deriv f) 2 μ) :
    dlsLoopSq (deriv f) = ∑ i : Fin n, dlsLoopSq (deriv (fun t => f t i)) := by
  rw [dlsLoopSq_coords hd]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [deriv_coord hf i] with t ht
  rw [ht]

/-- The two angular bands and their estimates in Rⁿ. The equalities of
squared norms express orthogonality in both Fourier sums. -/
theorem dls_vector_gap (hb : 0 < b) (hab : b ≤ ⌊a⌋ + (1:ℝ))
    (hf : AbsolutelyContinuousOnInterval f 0 𝓛) (hp : f 𝓛 = f 0)
    (hd : MemLp (deriv f) 2 μ) :
    ∃ u v : ℝ → Source n, f = u + v ∧
      AbsolutelyContinuousOnInterval u 0 𝓛 ∧ u 𝓛 = u 0 ∧ MemLp (deriv u) 2 μ ∧
      AbsolutelyContinuousOnInterval v 0 𝓛 ∧ v 𝓛 = v 0 ∧ MemLp (deriv v) 2 μ ∧
      dlsLoopSq f = dlsLoopSq u + dlsLoopSq v ∧
      dlsLoopSq (deriv f) = dlsLoopSq (deriv u) + dlsLoopSq (deriv v) ∧
      dlsLoopSq (deriv u) ≤ a^2 * dlsLoopSq u ∧ b^2 * dlsLoopSq v ≤ dlsLoopSq (deriv v) := by
  let u (t : ℝ) : Source n := WithLp.toLp 2 fun i => dlsLow ⌊a⌋ (fun x => f x i) t
  let v := f - u
  have hsm : ContDiff ℝ 1 u := contDiff_euclidean.mpr fun _ => dlsLow_smooth _ _
  have hu := hsm.contDiffOn.absolutelyContinuousOnInterval (a:=0) (b:=𝓛)
  have hv : AbsolutelyContinuousOnInterval v 0 𝓛 := hf.sub hu
  have hp' : u 𝓛 = u 0 := by ext i; exact dlsLow_period _ _
  have hp'' : v 𝓛 = v 0 := congrArg₂ (· - ·) hp hp'
  have hdu := dls_smooth_loop_deriv_memLp hsm
  have hdv := dls_loop_deriv_sub hf hd hsm
  let c (g : ℝ → Source n) (i : Fin n) (t : ℝ) := g t i
  have h (i : Fin n) :
      dlsLoopSq (c f i) = dlsLoopSq (c u i) + dlsLoopSq (c v i) ∧
      dlsLoopSq (deriv (c f i)) = dlsLoopSq (deriv (c u i)) + dlsLoopSq (deriv (c v i)) ∧
      dlsLoopSq (deriv (c u i)) ≤ a^2 * dlsLoopSq (c u i) ∧
        b^2 * dlsLoopSq (c v i) ≤ dlsLoopSq (deriv (c v i)) := by
    let e : Source n →L[ℝ] ℝ := EuclideanSpace.proj i
    exact dls_scalar_gap hb hab (e.lipschitzWith.comp_absolutelyContinuousOnInterval hf)
      (congrArg e hp) ((hd.continuousLinearMap_comp e).ae_eq (deriv_coord hf i).symm)
  refine ⟨u,v,(add_sub_cancel _ _).symm,hu,hp',hdu,hv,hp'',hdv,?_,?_,?_,?_⟩
  · rw [dlsLoopSq_coords (dls_loop_memLp hf),dlsLoopSq_coords (dls_loop_memLp hu),
      dlsLoopSq_coords (dls_loop_memLp hv),← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (h i).1
  · rw [dlsLoopSq_deriv_coords hf hd,dlsLoopSq_deriv_coords hu hdu,
      dlsLoopSq_deriv_coords hv hdv,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (h i).2.1
  · rw [dlsLoopSq_deriv_coords hu hdu,dlsLoopSq_coords (dls_loop_memLp hu),Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).2.2.1
  · rw [dlsLoopSq_deriv_coords hv hdv,dlsLoopSq_coords (dls_loop_memLp hv),Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).2.2.2

end LeanGeometry.QValued
