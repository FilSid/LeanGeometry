module

public import LeanGeometry.Ilmanen1995.GraphDiskSelection
public import LeanGeometry.Ilmanen1995.EmbeddedPartArea
import LeanGeometry.Ilmanen1995.PlaneSheetImprovement
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Whole embedded cut components at an individual regular center

For sufficiently small outer radii at a fixed center, the approximants
are entire connected components on cuts with radii in (r/4,r/2). Here
the limsup on the radius may depend on the center and the area tolerance.
The estimates and the fraction of the graph window remain uniform.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped ContDiff ENNReal Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M E X : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} {p : E} {r a s ε η : ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ}

omit [BorelSpace M] [BorelSpace E] in
/-- The common comparison ball is inside every regular cut, including
the first one. -/
public theorem HasEmbeddedComponentSequence.material_limits
    (h : HasEmbeddedComponentSequence S p a s η V) : HasMaterialSheetLimits S p a V := by
  obtain ⟨_,φ,t,A,hφ,_,hl,_,hv⟩ := h
  refine ⟨φ,A,hφ,fun i j ↦ ⟨(hl i).closed_part j,?_⟩,hv⟩
  have ho := ((hl i).open_part j).inter
    ((isOpen_ball (x := p) (ε := a)).preimage (S (φ i)).proper.continuous)
  rwa [inter_assoc, inter_eq_self_of_subset_right
    (preimage_mono (ball_subset_ball (hl i).1.1.1.le))] at ho

variable [SecondCountableTopology M]

/-- Each material component has all of the stated mass, including
its boundary. The same labels track position and tangent plane. -/
public theorem HasEmbeddedComponentSequence.hausdorff_limits
    (h : HasEmbeddedComponentSequence S p a s η V) :
    ∃ (φ : ℕ → ℕ) (t : ℕ → ℝ) (D : ℕ → Fin m → Set M), StrictMono φ ∧
      Tendsto t atTop (𝓝 s) ∧ (∀ i, (S (φ i)).IsComponentLabeling p a (t i) m (D i)) ∧
      (∀ i j, IsClosedEmbedding ((D i j).domRestrict (S (φ i)).position) ∧
        ∀ z ∈ closedBall p (t i), ∀ b ∈ Ioc (0:ℝ) (t i),
          (S (φ i)).area.real (D i j ∩ (S (φ i)).position ⁻¹' ball z b) <
            Real.pi*(1+η)*b^2) ∧
      (∀ j, VagueMeasureTendsto (fun n ↦ (S (φ n)).partVarifold (D n j)) atTop (V j)) ∧
      ∀ j, VagueMeasureTendsto (fun n ↦
        (μHE[2] : Measure E).restrict ((S (φ n)).position '' D n j))
        atTop (surfaceVarifoldMass (V j)) := by
  obtain ⟨_,φ,t,A,hφ,ht,hl,he,hv⟩ := h
  refine ⟨φ,t,A,hφ,ht,hl,he,hv,?_⟩
  intro j
  have hmass n := (hl n).image_area j (he n j).1
  simp_rw [← hmass]
  exact (hv j).surfaceVarifoldMass

variable [T2Space M] [IsManifold IP ∞ M] {F : ℝ × M → E} {μ : ℝ → Measure M}
    {y : E} {T : ℝ} {k t : ℕ → ℝ} {ν : ℝ → Measure E}
    {Q : Set E} {f : X → E} {A : EmbeddedShrinkerChartAtlas E}
    {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}

local notation "coeff" => ((3 + 8192 * 4) * 67108864 : ℝ)

/-- The disk estimates can be obtained directly from the whole-component
selection without replacing its marked limits. -/
public theorem HasEmbeddedComponentSequence.uniform_estimates [Nontrivial E]
    (h : HasEmbeddedComponentSequence S p (r/4) s η V)
    (hc : HasLocalUnitComponents W θ p s V)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    {Z : Set E} {τ : Z → SurfacePlane E} (hg : HasSurfaceTangentGraph W Z θ τ)
    (hs : r/4 ≤ s) (hη : η ∈ Ioc (0:ℝ) (1/10^14))
    (hε : ε ∈ Ioc (0:ℝ) (1/10^14)) {R : ℝ} (hR : 0 < R) (hr : r ∈ Ioc 0 (ε/R))
    (hb : ball p r ⊆ ball 0 R) (hm : Λ (ball p r) < ENNReal.ofReal (ε^2)) :
    HasUniformSheetEstimates S W θ p r (r/4) (coeff*ε) V := by
  have hr' := hr.1
  have ha : 0 < r/4 := by positivity
  have hcl := closedBall_subset_ball (x := p) (by linarith : r/4 < r)
  have hn := norm_add_lt_of_closedBall_subset_ball ha (hcl.trans hb)
  have hsize := (le_div_iff₀ hR).mp hr.2
  have hsmall : r/4 * (‖p‖ + r/4) ≤ ε :=
    (mul_le_mul (by linarith : r/4 ≤ r) hn.le (by positivity) hr.1.le).trans hsize
  have hΛ := (measure_mono hcl).trans_lt hm
  have hr1 : r ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hn.le hr'.le, hε.2, mul_nonneg hr'.le (norm_nonneg p)]
  have hv := (hc.sheets h hη.1).mono ha hs hη.2
  have hl := h.material_limits
  refine ⟨hv,hl,fun j ↦ ⟨?_,?_⟩⟩
  · intro q hq
    have hk := hv.improved_intrinsic_plane_curvature_le hg hl hsel j hε hsmall hΛ q hq
    linarith only [hk,hε.1]
  · intro q hq
    have ht := hv.improved_plane_graph_estimate hg hl hsel j hε hsmall hΛ hq
      (show r ∈ Icc (r/4) 1 from ⟨by linarith, hr1⟩)
    rw [show r / (r/4) = 4 by field_simp] at ht
    exact ht

end LeanGeometry.Ilmanen1995
