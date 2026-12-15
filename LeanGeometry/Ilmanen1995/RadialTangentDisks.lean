module

public import LeanGeometry.Ilmanen1995.IsolatedMarkDisk
public import LeanGeometry.Ilmanen1995.RadialTangentRescaling
public import LeanGeometry.Ilmanen1995.FiniteRadialMarks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite angular support and integral plane disks of radial tangents -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => ℝ × ℝ

variable [MeasurableSpace E] [BorelSpace E]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]

variable {ι : Type*} {l : Filter ι}

variable [l.NeBot] (S : ℕ → ProperImmersedSurfaceSlice M E)
  (h3 : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target)
  {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
  (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
  (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
  {x : E} {r : ι → ℝ} (hr : Tendsto r l (𝓝[>] 0))
  {V : Measure (SurfaceVarifoldPoint E)} [V.Regular]
  (ht : VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale x (r i) W) l V)
  (hrad : ∀ᵐ q ∂V, q.2.val q.1 = q.1)
  (hs : ∀ R : ℝ, 0 ≤ R → surfaceVarifoldMass V (Metric.sphere 0 R) = 0)

include h3 hV hΛ hr ht hrad hs in
/-- On each bounded ball a radial marked tangent of an immersed limit
is carried by finitely many directions, even at a curvature atom. -/
public theorem finite_marks_of_radial_tangent {R : ℝ} (hR : 0 < R) :
    ∃ F : Set (SurfacePlane E), F.Finite ∧ ∀ᵐ q ∂V, ‖q.1‖ ≤ R → q.2 ∈ F := by
  let a := R+1
  have ha : 0 < a := by unfold a; positivity
  let U := parabolicSurfaceVarifoldRescale 0 a V
  let : U.Regular := regular_parabolicSurfaceVarifoldRescale 0 ha V
  obtain ⟨hr',ht'⟩ := rescaled_spatial_tangent hr ht ha
  obtain ⟨hrad',hs'⟩ := radial_parabolicSurfaceVarifoldRescale_zero hrad hs ha
  obtain ⟨hnb,T,_,hT,hv,hk,hann⟩ := exists_immersed_family_of_vague_tangent S h3 hV hΛ x hr' ht'
  have hz : surfaceVarifoldMass U {0} = 0 := by simpa using hs' 0 le_rfl
  obtain ⟨F,hf,_,hF⟩ := finite_marks_of_radial_concentration T hT hv hz hrad' hk (hann inferInstance)
  have hmem : ∀ᵐ q ∂V, (a⁻¹ • q.1,q.2) ∈ U.support :=
    (ae_parabolicSurfaceVarifoldRescale_zero_iff ha).mp Measure.support_mem_ae
  refine ⟨F,hf,?_⟩
  filter_upwards [hmem] with q hq h
  apply hF _ hq
  change ‖a⁻¹ • q.1‖ < 1
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,inv_mul_lt_iff₀ ha,mul_one]
  exact h.trans_lt (lt_add_one _)

include h3 hV hΛ hr ht hrad hs in
/-- At every radius each fixed direction contributes an integer
multiple of the entire plane disk in the joint measure. -/
public theorem exists_nat_markedBall_of_radial_tangent (Q : SurfacePlane E)
    {R : ℝ} (hR : 0 < R) :
    ∃ n : ℕ, V.restrict (Q.markedBall R) =
      (n : ℝ≥0∞) • Q.markedArea.restrict (Q.markedBall R) := by
  let U := parabolicSurfaceVarifoldRescale 0 R V
  let : U.Regular := regular_parabolicSurfaceVarifoldRescale 0 hR V
  obtain ⟨hr',ht'⟩ := rescaled_spatial_tangent hr ht hR
  obtain ⟨hrad',hs'⟩ := radial_parabolicSurfaceVarifoldRescale_zero hrad hs hR
  obtain ⟨hnb,T,_,hT,hv,hk,_⟩ := exists_immersed_family_of_vague_tangent S h3 hV hΛ x hr' ht'
  obtain ⟨F,hf,hF⟩ := finite_marks_of_radial_tangent S h3 hV hΛ hr' ht' hrad' hs'
    (by norm_num : (0:ℝ) < 5)
  obtain ⟨n,hn⟩ := exists_nat_restrict_markedBall_of_finite_marks T hT hv hk hf hF hrad'
    (hs' 1 zero_le_one) Q
  exact ⟨n,Q.restrict_markedBall_of_rescale hR hn⟩

end LeanGeometry.Ilmanen1995
