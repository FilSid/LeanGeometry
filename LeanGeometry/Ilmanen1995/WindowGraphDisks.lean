module

public import LeanGeometry.Ilmanen1995.WindowSequences
public import LeanGeometry.Ilmanen1995.LabeledComponentDisks
public import LeanGeometry.Ilmanen1995.UniformGraphDisks
import LeanGeometry.Ilmanen1995.PlaneSheetImprovement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Ilmanen (1995), (22)–(23), with the actual embedded cut components

Select a common radius in the original range and retain all the marked
limit measures, including any sheet missing the center. The approximating
pieces are the pairwise disjoint whole components of the closed material
cut. The area normalizing factor for a two-plane is π.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology Metric ProperImmersedSurfaceSlice
open scoped ContDiff Manifold ENNReal

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [BorelSpace E] [Nonempty M] {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν μ : ℝ → Measure E} {Λ : Measure E} [Λ.Regular]
    {p y : E} {θ : E → ℝ} {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
    {A : Set E} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {D d T C ε a r R : ℝ} {B : ℝ → ℝ}

local notation "coeff" => ((3 + 8192 * 4) * 67108864 : ℝ)

/-- Every input window satisfying (22) admits a further subsequence of
whole embedded disks and a common estimate (23) for those very limits. -/
public theorem HasIntegralGaussianBlowup.window_graph_disks
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F ρ y T k t S W (ν (-1)) Λ C B)
    (hd : d ≤ D) (hε : ε ∈ Ioc 0 (windowTolerance D))
    (hp : p ∈ (ν (-1)).support) (hR : 0 < R) (hr : r ∈ Ioc 0 (ε/R))
    (hb : ball p r ⊆ ball 0 R)
    (hm : Λ (ball p r) < ENNReal.ofReal (ε^2)) :
    ∃ n : ℕ, 0 < n ∧ n ≤ windowCountBound D ∧ ∃ s ∈ Ioo (r/4) (r/2),
      ∃ V : Fin n → Measure (SurfaceVarifoldPoint E),
        HasEmbeddedComponentSequence S p (r/4) s (windowExcess D ε) V ∧
        HasLocalUnitSheets W θ p s (windowExcess D ε) V ∧
        (∑ j, V j) = W.restrict (Prod.fst ⁻¹' ball p s) ∧
        HasUniformSheetEstimates S W θ p r (r/4) (coeff*ε) V ∧
        HasConcentricGraphDisks W p r (s/819200) (coeff*ε) V := by
  obtain ⟨n,hn,hn',s,hs,V,he,hc,hsum⟩ := h.window_sequence hsel hd hε hp hr.1 hm
  obtain ⟨L,hL,_⟩ := (P 0 p).property
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (lt_of_lt_of_le (show 0 < Module.finrank ℝ L by rw [hL]; norm_num) (Submodule.finrank_le L))
  have hη := (window_budget hε).2.2.2.2.1
  have hg := h.2.2.2.2.1
  have hε' : ε ∈ Ioc (0:ℝ) (1/10^14) := ⟨hε.1,hε.2.trans (windowTolerance_le D)⟩
  have hr' := hr.1
  have ha : 0 < r/4 := by positivity
  have hcl := closedBall_subset_ball (x := p) (by linarith : r/4 < r)
  have hnorm := norm_add_lt_of_closedBall_subset_ball ha (hcl.trans hb)
  have hsize := (le_div_iff₀ hR).mp hr.2
  have hsmall : r/4 * (‖p‖ + r/4) ≤ ε :=
    (mul_le_mul (by linarith : r/4 ≤ r) hnorm.le (by positivity) hr.1.le).trans hsize
  have hΛ := (measure_mono hcl).trans_lt hm
  have hr1 : r ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hnorm.le hr'.le, hε'.2, mul_nonneg hr'.le (norm_nonneg p)]
  have hv := hc.mono ha hs.1.le hη
  have hl := he.material_limits
  have hu : HasUniformSheetEstimates S W θ p r (r/4) (coeff*ε) V := by
    refine ⟨hv,hl,fun j ↦ ⟨?_,?_⟩⟩
    · intro q hq
      have hk := hv.improved_intrinsic_plane_curvature_le hg hl hsel j hε' hsmall hΛ q hq
      linarith only [hk,hε.1]
    · intro q hq
      have ht := hv.improved_plane_graph_estimate hg hl hsel j hε' hsmall hΛ hq
        (show r ∈ Icc (r/4) 1 from ⟨by linarith, hr1⟩)
      rw [show r / (r/4) = 4 by field_simp] at ht
      exact ht
  refine ⟨n,hn,hn',s,hs,V,he,hc,hsum,hu,?_⟩
  exact hu.disks (by linarith) (by linarith only [hε'.2])
    ⟨by linarith only [ha,hs.1],by linarith only [hs.2]⟩

end LeanGeometry.Ilmanen1995
