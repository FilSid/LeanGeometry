module

public import LeanGeometry.Ilmanen1995.ExcisedAtlasEnds
public import LeanGeometry.Ilmanen1995.ExcisedMaterialSequence
public import LeanGeometry.Ilmanen1995.BlowupAtlasUnconditionalEnds
import LeanGeometry.Ilmanen1995.RadialEndCap
import Mathlib.Tactic.Choose

/-! # Removing the positive inner radii on the regular limit atlas

Ilmanen (1995), §4, Theorem 1(iii), pp. 20–21 and 24–25. The radial
coordinates are used only on the original regular surface. The resulting
diffeomorphism can be composed with the inclusion into a conformal filling
of the same surface. The choice of caps precedes all choices of seam balls.
-/

namespace LeanGeometry.Ilmanen1995

open Function Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ} {Q : Set E} {ε : ℝ}

/-- Use the actual radial ends of this blowup. Every buffered cut for the
resulting caps works, with independently chosen inner radii. The charts on
the two open sets come from the original plane atlas. -/
public theorem UnconditionalShrinkerAtlasData.exists_end_comparison
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B) :
    ∃ cap : E → ℝ, (∀ q ∈ Q, 0 < cap q) ∧
      ∀ {Z : Set E} {a b δ R : ℝ} {r : E → ℝ}, ExcisedSliceBuffer Q cap Z a b δ →
        R ∈ Ioo a b → (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) →
        ∃ V U : Opens D.atlas.manifold,
          (V : Set _) = D.atlas.immersion ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) ∧
          (U : Set _) = D.atlas.immersion ⁻¹' (ball 0 R \ Q) ∧
          ∃ e : Diffeomorph IP IP V U ∞, ∀ x : V,
            (∀ q ∈ Z, D.atlas.immersion x.val ∉ ball q (3 * δ)) → (e x).val = x.val := by
  let _ : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
  obtain ⟨ι, φ, c, w, hφ, hw, hrad, _, _, hfin, hat, hT2, _, _, hcont, _, hpre,
    _, _, hcompact, _⟩ := unconditional_theorem1_punctureFilling h hsel hQ D
  choose! cap hpos hbelow hcover using
    exists_radialEndCap hφ hw hrad hfin hT2 hcont hpre hcompact
  have havoid (x : D.atlas.manifold) : D.atlas.immersion x ∉ Q := by
    have hx : D.atlas.immersion x ∈ (ν (-1)).support \ Q := D.range_eq ▸ mem_range_self x
    exact hx.2
  refine ⟨cap, hpos, ?_⟩
  intro Z a b δ R r H hR hr
  have hc := H.exists_diffeomorph_punctured hR hr D.atlas.continuous_immersion havoid
    hφ hat hw hrad hfin hbelow hcover
  have hplane : chartedSpacePlaneOfComplex D.atlas.manifold =
      (inferInstance : ChartedSpace Plane D.atlas.manifold) :=
    chartedSpacePlaneOfComplex_chartedSpaceComplexOfPlane _ _
  rw [hplane] at hc
  exact hc

/-- The material and limit cuts use the same radii and diagonal. The
diffeomorphisms in this statement compare the two domains on the limit side. -/
public theorem UnconditionalShrinkerAtlasData.exists_excised_material_and_atlas
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B) :
    ∃ cap R r L, (∀ q ∈ Q, 0 < cap q) ∧
      IsExcisedMaterialSequence Q cap (fun j ↦ (S (D.diag j)).position) D.atlas.immersion R r L ∧
      ∀ n, ∃ V U : Opens D.atlas.manifold,
        (V : Set _) = D.atlas.immersion ⁻¹' (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)) ∧
        (U : Set _) = D.atlas.immersion ⁻¹' (ball 0 (R n) \ Q) ∧
        Nonempty (Diffeomorph IP IP V U ∞) := by
  obtain ⟨cap, hcap, hcomp⟩ := D.exists_end_comparison h hsel hQ
  obtain ⟨R, r, L, hseq⟩ := exists_excisedMaterialSequence (F := fun j ↦ (S (D.diag j)).position)
    (fun R hR ↦ (hQ.2.2.2.2.2.1 R hR).1) hQ.2.2.2.1 hcap
    (fun j ↦ (hsel.1.2.2.2.1 (D.diag j)).2.2.2.2.1)
    (fun j ↦ (S (D.diag j)).proper) D.atlas.contMDiff_immersion
  refine ⟨cap, R, r, L, hcap, hseq, fun n ↦ ?_⟩
  obtain ⟨a, b, δ, Z, H, hR, hr, _⟩ := hseq.cuts n
  obtain ⟨V, U, hV, hU, e, _⟩ := hcomp H hR hr
  exact ⟨V, U, hV, hU, ⟨e⟩⟩

end LeanGeometry.Ilmanen1995
