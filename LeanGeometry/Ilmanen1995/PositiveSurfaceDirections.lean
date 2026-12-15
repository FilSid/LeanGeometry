module

public import LeanGeometry.Ilmanen1995.UniformHeightDisks
public import LeanGeometry.Ilmanen1995.UniformPlaneApproximation
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # From support convergence to positive tangent directions -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Local Hausdorff convergence detects every limiting direction as a
positive tangent direction of the original closed set. -/
public theorem TendstoLocallyHausdorff.subset_posTangentConeAt
    {A B : Set E} {x : E} {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (hz : Tendsto r atTop (𝓝 0))
    (ht : TendstoLocallyHausdorff (fun i ↦ {z | x + r i • z ∈ A}) B) :
    B ⊆ posTangentConeAt A x := by
  intro y hy
  obtain ⟨s,_,hs,h0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hA (j : ℕ) : ∃ i ≥ j, ∃ z, x + r i • z ∈ A ∧ dist z y < s j := by
    obtain ⟨i,hi,_,hB⟩ := ((eventually_ge_atTop j).and
      (ht {y} isCompact_singleton _ (hs j))).exists
    obtain ⟨z,hz',hz''⟩ := Metric.mem_thickening_iff.mp (hB ⟨mem_singleton y,hy⟩)
    exact ⟨i,hi,z,hz',by rwa [dist_comm]⟩
  choose φ hφ z hmem hdist using hA
  have hφ' : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have ht' : Tendsto z atTop (𝓝 y) := tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_const_nhds.squeeze h0 (fun _ ↦ dist_nonneg) (fun j ↦ (hdist j).le))
  refine mem_tangentConeAt_of_seq atTop (fun i ↦ ((r (φ i))⁻¹).toNNReal)
    (fun i ↦ r (φ i) • z i) ?_ (Eventually.of_forall hmem) ?_
  · simpa using (hz.comp hφ').smul ht'
  apply ht'.congr'
  filter_upwards with i
  rw [NNReal.smul_def,Real.coe_toNNReal _ (inv_nonneg.mpr (hr _).le),inv_smul_smul₀ (hr _).ne']

variable {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
  {θ : E → ℝ} {x : E}

/-- A full linear two-plane lies in the positive tangent cone at each
point of relatively minimal density. -/
public theorem IsWeakStaticSurfaceShrinker.exists_plane_le_posTangentConeAt
    (h : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ x ≤ θ y) :
    ∃ L : Submodule ℝ E, Module.finrank ℝ L = 2 ∧
      (L : Set E) ⊆ posTangentConeAt (surfaceVarifoldMass W).support x := by
  obtain ⟨r,_,hr,hz⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  obtain ⟨φ,P,hφ,_,ht⟩ := h.exists_moving_plane_subseq hθ hx hmin (fun _ ↦ hx)
    tendsto_const_nhds hr hz
  obtain ⟨L,hL,he⟩ := P.property
  refine ⟨L,hL,fun v hv ↦ ht.subset_posTangentConeAt (r := r ∘ φ)
    (fun _ ↦ hr _) (hz.comp hφ.tendsto_atTop) ?_⟩
  exact show P.val v = v from he ▸ Submodule.starProjection_eq_self_iff.mpr hv

end LeanGeometry.Ilmanen1995
