module

import LeanGeometry.Ilmanen1995.LiftedDiskFilling
import LeanGeometry.Ilmanen1995.AtlasPrescribedSubdisks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Util.AssertNoSorry

/-! # Fill and glue on the chosen atlas diagonal -/

namespace LeanGeometryTests.IlmanenLiftedDiskFilling

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.CollaredRegion
open Filter Function Set MeasureTheory Metric TopologicalSpace
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)

variable {ι M E : Type*} [Finite ι] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E}
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C L : ℝ} {B : ℝ → ℝ} {Q : Set E} {ε : ℝ}

-- The same escape estimates supply the prescribed disk fillings and the
-- two-sided overlap in gluing. Only the original limit components are tested.
example (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    ∃ δ₀ > 0, ∀ᶠ j in atTop,
      let X := (S (D.diag j)).position
      let G := D.atlas.immersion
      ∀ (V : Opens D.atlas.manifold) (T : ι → Opens D.atlas.manifold)
        (b : ∀ i, Diffeomorph IP IP (T i) modelDisk ∞)
        (e : ι → OpenPartialHomeomorph D.atlas.manifold ℂ),
        (∀ i, (e i).source = T i) → (∀ i, (e i).target = ball 0 (9 / 4)) →
        (∀ i (x : T i), e i x.val = Complex.equivRealProdCLM.symm (b i x).val) →
        Pairwise (Disjoint on fun i ↦ (T i : Set D.atlas.manifold)) → (∀ i, T i ≤ V) →
        (∀ i, IsLocalDiffeomorphOn IC IP ∞ (e i).symm collarAnnulus) →
        (∀ i, InjOn (e i).symm collarAnnulus) →
        let B := (V : Set D.atlas.manifold) \ ⋃ i, (e i).symm '' closedBall 0 2
        ∀ (Ω : Set D.atlas.manifold) (Φ : D.atlas.manifold → M),
        IsLocalDiffeomorphOn IP IP ∞ Φ Ω → InjOn Φ Ω →
        B ⊆ Ω → (∀ i, (e i).symm '' collarAnnulus ⊆ Ω) →
        let p := fun i ↦ X (Φ ((e i).symm (17 / 8)))
        ∀ (a : ι → ℝ) (ζ ξ δ : ℝ), (∀ i, a i ∈ Ioo (0 : ℝ) ξ) →
        ζ < ξ → 6 * ξ < δ → (∀ y ∈ Ω, dist (X (Φ y)) (G y) < ζ) →
        (∀ i, MapsTo G (T i) (closedBall (p i) ξ)) →
        (∀ y ∈ V, ∀ c, ¬ connectedComponentIn (V : Set D.atlas.manifold) y ⊆ G ⁻¹' closedBall c δ) →
        (∀ i, p i ∈ K) → (∀ i, 2 * a i ≤ δ₀) →
        (∀ i, MapsTo (Φ ∘ (e i).symm) collarAnnulus (X ⁻¹' ball (p i) (a i))) →
        ∃ (U : Opens M) (g : Diffeomorph IP IP V U ∞),
          (∀ y : V, y.val ∈ B → (g y).val = Φ y.val) ∧
          (∀ i (y : V), y.val ∈ T i → X (g y).val ∈ ball (p i) (2 * a i)) ∧
          ∀ y : V, dist (X (g y).val) (G y.val) < 3 * ξ := by
  obtain ⟨δ₀, hδ₀, hev⟩ := D.exists_prescribed_subdisks h hsel hQ hd hε hK hKQ
  refine ⟨δ₀, hδ₀, ?_⟩
  filter_upwards [hev] with j hfill
  intro X G V T b e hs ht hb hT hTV he hi B Ω Φ hloc hinj hBW hann
    p a ζ ξ δ ha hζ hξδ hdist hTsub hlarge hp haδ hball
  obtain ⟨U, g, hg, hcontrol⟩ := exists_glued_lifted_disk_filling V T b e hs ht hb hT hTV
    he hi Φ hloc hinj hBW hann X G D.atlas.continuous_immersion p (fun _ ↦ rfl) a ha hζ hξδ
    hdist hTsub hlarge hp haδ hball hfill
  refine ⟨U, g, hg, hcontrol, ?_⟩
  intro y
  by_cases h : y.val ∈ ⋃ i, (e i).symm '' closedBall 0 2
  · obtain ⟨i, w, hw, hwy⟩ := mem_iUnion.mp h
    have hw' : w ∈ (e i).target := by
      rw [ht]
      exact closedBall_subset_ball (by norm_num : (2 : ℝ) < 9 / 4) hw
    have hy : y.val ∈ T i := hwy ▸ (hs i).subset ((e i).map_target hw')
    have hx := mem_ball.mp (hcontrol i y hy)
    have hv := mem_closedBall.mp (hTsub i hy)
    linarith only [hx, hv, (ha i).2, dist_triangle_right (X (g y).val) (G y.val) (p i)]
  · have hy : y.val ∈ B := ⟨y.property, h⟩
    rw [hg y hy]
    have hl := hdist y.val (hBW hy)
    linarith only [hl, hζ, dist_nonneg (x := X (Φ y.val)) (y := G y.val)]

assert_no_sorry lifted_disk_escape_bounds
assert_no_sorry exists_lifted_disk_filling
assert_no_sorry exists_glued_lifted_disk_filling

end LeanGeometryTests.IlmanenLiftedDiskFilling
