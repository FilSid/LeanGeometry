module

import LeanGeometry.Ilmanen1995.AtlasMaterialLabels
import LeanGeometry.Ilmanen1995.AtlasMaterialCuts
import Mathlib.Util.AssertNoSorry

/-! # Fiber labels for covering cuts from the blowup selection -/

namespace LeanGeometryTests.IlmanenAtlasMaterialLabels

open Filter Function Set MeasureTheory Topology LeanGeometry.Ilmanen1995
open ProperImmersedSurfaceSlice
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
    [IsManifold IP ∞ M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ}
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {Λ : Measure E} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ}

-- One atlas for all centers, one family of charts for all choices of the radius.
-- Both uniqueness assertions use containment in the original material manifold.
example [Nonempty M] [Λ.Regular]
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C B) :
    ∃ Q, HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold d) B ∧
      ∃ D : UnconditionalShrinkerAtlasData M E S W ν θ Q,
        ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ, 0 < n ∧ θ p = n ∧
          ∃ i : ↥(D.atlas.immersion ⁻¹' {p}) → D.atlas.ι,
            (∀ q, q.val ∈ range (D.atlas.ιMap (i q))) ∧
            ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ k in atTop,
              (∃ r, (S (D.diag k)).IsCoveringMaterialCut p a r n) ∧
              ∀ r, (S (D.diag k)).IsCoveringMaterialCut p a r n →
                let K := (S (D.diag k)).position ⁻¹' Metric.closedBall p r
                (∀ c : ConnectedComponents K, ∃! q, materialComponent c ⊆ D.compSet (i q) k) ∧
                (∀ q, ∃! c : ConnectedComponents K, materialComponent c ⊆ D.compSet (i q) k) ∧
                ∀ q, ∃ c : ConnectedComponents K, materialComponent c = D.compSet (i q) k ∩ K := by
  obtain ⟨Q,hQ,D,_,hcuts⟩ := h.exists_atlas_with_nested_cuts hsel le_rfl
  refine ⟨Q,hQ,D,fun p hp ↦ ?_⟩
  obtain ⟨n,hn,hθ,hcut⟩ := hcuts p hp
  obtain ⟨i,hi,_,he⟩ := D.exists_fiber_material_labels h hsel hp hθ hcut
  refine ⟨n,hn,hθ,i,fun q ↦ (hi q).1,?_⟩
  filter_upwards [he] with a ha
  filter_upwards [ha] with k hk
  refine ⟨hk.1,fun r hr ↦ ?_⟩
  obtain ⟨e,hlabel,heq⟩ := hk.2 r hr
  refine ⟨fun c ↦ ⟨e c,(hlabel c _).mpr rfl,fun q hq ↦ ((hlabel c q).mp hq).symm⟩,?_,?_⟩
  · intro q
    refine ⟨e.symm q,(hlabel _ q).mpr (e.apply_symm_apply q),fun c hc ↦ ?_⟩
    exact e.injective (((hlabel c q).mp hc).trans (e.apply_symm_apply q).symm)
  · intro q
    exact ⟨e.symm q,by rw [heq,e.apply_symm_apply]⟩

assert_no_sorry UnconditionalShrinkerAtlasData.exists_fiber_material_labels

end LeanGeometryTests.IlmanenAtlasMaterialLabels
