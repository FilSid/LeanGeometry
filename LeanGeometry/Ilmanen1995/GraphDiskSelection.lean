module

public import LeanGeometry.Ilmanen1995.AtlasGraphDisks
public import LeanGeometry.Ilmanen1995.SelectedAtlas
public import LeanGeometry.Ilmanen1995.ConcentrationThreshold
import Mathlib.Tactic.Linarith

/-! # Uniform graph disks for the material selection and its atlas

The outer ball and tolerance are chosen after the selection. Only the
auxiliary decomposition into marked limits can depend on the ball. In
particular, a whole interval of radii uses one common family of labels.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E X : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- At every admissible scale in (22), one marked family gives (23) in
the same atlas over all the indicated smaller balls. -/
@[expose] public def HasSelectedGraphWindows (S : ℕ → ProperImmersedSurfaceSlice M E)
    (W : Measure (SurfaceVarifoldPoint E)) (Λ ν : Measure E) (Q : Set E) (θ : E → ℝ)
    (f : X → E) (A : EmbeddedShrinkerChartAtlas E) (D σ K ε₀ : ℝ) : Prop :=
  ∀ {ε : ℝ}, ε ∈ Ioc 0 ε₀ → ∀ p ∈ ν.support, ∀ {r R : ℝ},
    0 < R → r ∈ Ioc 0 (ε/R) → ball p r ⊆ ball 0 R →
    Λ (ball p r) < ENNReal.ofReal (ε^2) →
    ball p r ⊆ Qᶜ ∧ ∃ m : ℕ, 0 < m ∧ m ≤ ⌈gaussianBallGrowthConstant * |D| + 1⌉₊ ∧
      ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
        HasUniformSheetEstimates S W θ p r (204800*σ*r) (K*ε) V ∧
        ∀ s ∈ Icc (r/4) (r/2), HasAtlasGraphDisks W ν Q θ f A p r (σ*s) (K*ε) V

/-- The same three constants work for every selection and every atlas
identification, independently of the dimension of the ambient space. -/
public theorem exists_selected_graph_windows (D : ℝ) :
    ∃ σ ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
      [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
      [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
      {μ ν : ℝ → Measure E} {y : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
      {Z : Set E} {θ : E → ℝ} {τ : Z → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
      {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
      {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}
      {Q : Set E} {X : Type*} [TopologicalSpace X] {f : X → E} {A : EmbeddedShrinkerChartAtlas E}
      {Y : Opens X} (b : A.manifold ≃ Y),
      HasIntegralGaussianBlowup μ y T ν W Z θ τ P d →
      HasGaussianBlowupSelection F ρ y T k t S W (ν (-1)) Λ C B → d ≤ D →
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold D) B →
      range f = (ν (-1)).support →
      (∀ z ∈ (ν (-1)).support \ Q, (Nat.card (f ⁻¹' {z}) : ℝ) = θ z) →
      (Y : Set X) = f ⁻¹' Qᶜ → (∀ z, f (b z).val = A.immersion z) →
      HasSelectedGraphWindows S W Λ (ν (-1)) Q θ f A D σ K ε₀ := by
  obtain ⟨σ,hσ,K,hK,e,he,hu⟩ := exists_uniform_graph_disks D
  refine ⟨σ,hσ,K,hK,min e (branchedConcentrationThreshold D),
    lt_min he (branchedConcentrationThreshold_pos D), ?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W Z θ τ P F ρ k t S Λ _ C B Q X _ f A Y b
    h hsel hd hQ hf hθ hw hb ε hε p hp r R hR hr hball hΛ
  obtain ⟨m,hm,hN,V,hv,hD⟩ := hu h hsel hd ⟨hε.1,hε.2.trans (min_le_left ..)⟩ p hp
    hR hr hball hΛ
  have havoid : ball p r ⊆ Qᶜ := by
    intro z hz hzQ
    rw [hQ.1] at hzQ
    have hq : ENNReal.ofReal (branchedConcentrationThreshold D ^ 2) ≤ Λ {z} := hzQ
    exact hΛ.not_ge ((ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ hε.1.le (hε.2.trans (min_le_right ..)) 2)).trans
        (hq.trans (measure_mono (singleton_subset_iff.mpr hz))))
  refine ⟨havoid,m,hm,hN,V,hv,?_⟩
  intro s hs
  have hsr := mul_le_mul_of_nonneg_left hs.2 hσ.1.le
  have hpos := mul_pos hσ.1 hr.1
  have ht := mul_pos hσ.1 ((div_pos hr.1 (by norm_num : (0:ℝ) < 4)).trans_le hs.1)
  exact hv.atlas_disks (hD s hs) h.2.2.2.2.1 h.2.2.2.1 hf hθ b hw hb hr.1 ht
    (by linarith) ((ball_subset_ball (by linarith [mul_le_of_le_one_left hr.1.le hσ.2.le])).trans
      havoid)


/-- Retain the density, varifold, curvature measure and material slices
of the exhaustion. No re-selection of the flow or threshold set is used. -/
@[expose] public def HasGraphDiskSelection (F : ℝ × M → E) (μ : ℝ → Measure M)
    (y : E) (T D : ℝ) (G : ℕ) (k t : ℕ → ℝ) (ν : ℝ → Measure E) (Q : Set E) (θ : E → ℝ)
    (f : X → E) (A : EmbeddedShrinkerChartAtlas E) : Prop :=
  let m := fun s ↦ (μ s).map (fun x ↦ F (s, x))
  let C := gaussianBallGrowthConstant * D
  let B := fun R ↦ (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
  ∃ (W : Measure (SurfaceVarifoldPoint E)) (Z : Set E) (τ : Z → SurfacePlane E)
      (P : ℝ → E → SurfacePlane E) (d : ℝ) (Λ : Measure E)
      (S : ℕ → ProperImmersedSurfaceSlice M E),
    d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W Z θ τ P d ∧ Λ.Regular ∧
    HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B ∧
    HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold D) B ∧
    HasSelectedAtlas S W ν θ Q A ∧
    ∃ σ ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      HasSelectedGraphWindows S W Λ (ν (-1)) Q θ f A D σ K ε₀

end LeanGeometry.Ilmanen1995
