module

public import LeanGeometry.GMT.QValued.DLSTraceChart
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Lipschitz boundaries admit volume-preserving local charts

For the bounded Euclidean domains in DLS, Definition 0.7, the geometric
hypothesis is a local graph description in translated orthonormal
coordinates. Only the heights on the local tangential projection matter.
We extend these heights by the scalar Lipschitz extension theorem and
absorb the translations into the defining function of a global epigraph.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace Set
open scoped NNReal

variable {n : ℕ} {Ω : Opens (Source (n+1))}

/-- Near each boundary point the open set coincides with a chart domain. -/
@[expose] def HasDLSBoundaryCharts (Ω : Opens (Source (n+1))) : Prop :=
  ∀ y ∈ frontier (Ω : Set (Source (n+1))),
    ∃ (c : DLSTraceChart n) (s : Set (Source (n+1))),
      IsOpen s ∧ y ∈ s ∧ ∀ x ∈ s, x ∈ Ω ↔ x ∈ c.domain

/-- The local Lipschitz graph condition. Both the origin and the
orthonormal frame are local choices. Boundedness is imposed separately. -/
@[expose] def IsDLSLipschitzDomain (Ω : Opens (Source (n+1))) : Prop :=
  ∀ y ∈ frontier (Ω : Set (Source (n+1))),
    ∃ (s : Set (Source (n+1))) (a : Source (n+1))
      (A : WithLp 2 (ℝ × Source n) ≃ₗᵢ[ℝ] Source (n+1)) (φ : Source n → ℝ) (K : ℝ≥0),
      IsOpen s ∧ y ∈ s ∧ LipschitzOnWith K φ ((fun x => (A.symm (x - a)).snd) '' s) ∧
      ∀ x ∈ s, x ∈ Ω ↔ φ (A.symm (x - a)).snd < (A.symm (x - a)).fst

/-- Local Lipschitz graphs suffice for the volume-preserving chart condition. -/
theorem IsDLSLipschitzDomain.charts (h : IsDLSLipschitzDomain Ω) : HasDLSBoundaryCharts Ω := by
  intro y hy
  obtain ⟨s,a,A,φ,K,hs,hy',hφ,hΩ⟩ := h y hy
  obtain ⟨g,hg,he⟩ := hφ.extend_real
  let G (t : Source n) := g (t - (A.symm a).snd) + (A.symm a).fst
  have hG : LipschitzWith K G := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    unfold G
    rw [dist_add_right]
    exact (hg.dist_le_mul _ _).trans_eq (by rw [dist_sub_right])
  refine ⟨DLSTraceChart.ofGraph A hG,s,hs,hy',fun x hx => ?_⟩
  have hx' : φ (A.symm (x - a)).snd = g (A.symm (x - a)).snd :=
    he (mem_image_of_mem (fun x => (A.symm (x - a)).snd) hx)
  rw [hΩ x hx,hx',DLSTraceChart.mem_ofGraph_domain,map_sub,WithLp.sub_snd,WithLp.sub_fst]
  exact lt_sub_iff_add_lt

end LeanGeometry.QValued
