module

import LeanGeometry.Ilmanen1995.MaterialSheetDisks
import LeanGeometry.Ilmanen1995.AtlasMaterialCuts
import Mathlib.Util.AssertNoSorry

/-! # Disk charts for all labels of a fixed regular point on one late slice -/

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

example
    {S : ProperImmersedSurfaceSlice M E} {p : E} {a r : ℝ} {m : ℕ}
    (h : S.IsCoveringMaterialCut p a r m) (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position)
    (c : ConnectedComponents ↥(S.position ⁻¹' closedBall p r)) :
    ∃ C : CollaredRegion M, C.SigmaBar = materialComponent c ∧
      ∃ e : Diffeomorph IP IP C.uOpen CollaredRegion.modelDisk ∞,
        ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
          (e ⟨C.ψ w, C.hψ_maps ⟨one_lt_two.trans_le hw.1, hw.2⟩⟩).val =
            Complex.equivRealProdCLM w :=
  h.exists_material_disk hS c

example
    [Nonempty M] {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d L : ℝ} {B : ℝ → ℝ}
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ L B)
    (hd : d ≤ L) :
    ∃ Q, HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold L) B ∧
    ∃ D : UnconditionalShrinkerAtlasData M E S W ν θ Q, ∀ p ∈ (ν (-1)).support \ Q,
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop, ∃ r ∈ Ioo a (a * 2),
    ∃ C : ↥(D.atlas.immersion ⁻¹' {p}) → CollaredRegion M,
      (⋃ q, (C q).SigmaBar) = (S (D.diag j)).position ⁻¹' closedBall p r ∧
      Pairwise (Disjoint on fun q ↦ (C q).SigmaBar) ∧
      ∀ q, Nonempty (Diffeomorph IP IP (C q).uOpen CollaredRegion.modelDisk ∞) := by
  obtain ⟨Q, hQ, D, _, hcuts⟩ := h.exists_atlas_with_nested_cuts hsel hd
  refine ⟨Q, hQ, D, ?_⟩
  intro p hp
  obtain ⟨n, _, hθ, hn⟩ := hcuts p hp
  obtain ⟨i, _, hev⟩ := D.exists_material_sheet_disks h hsel hp hθ hn
  filter_upwards [hev] with a ha
  filter_upwards [ha] with j hj
  obtain ⟨r, hr, _, C, _, hc, hd, hD⟩ := hj
  exact ⟨r, hr, C, hc, hd, fun q ↦ ⟨(hD q).choose⟩⟩

assert_no_sorry IsCoveringMaterialCut.exists_material_disk
assert_no_sorry UnconditionalShrinkerAtlasData.exists_material_sheet_disks
