module

import LeanGeometry.Ilmanen1995.AtlasCompactSubsurface
import Mathlib.Util.AssertNoSorry

/-! # Compact regular bands on the original plane atlas -/

namespace LeanGeometryTests.IlmanenAtlasCompactSubsurface

open Function MeasureTheory Set LeanGeometry.Ilmanen1995
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {Λ : Measure E} {B : ℝ → ℝ} {ε L : ℝ}

example {K U : Set D.atlas.manifold} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ P : CompactSmoothSubsurface D.atlas.manifold ∞, K ⊆ interior P.carrier ∧ P.carrier ⊆ U :=
  exists_compactSmoothSubsurface_between hK hU hKU

example (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L)) (y : D.atlas.manifold) :
    Λ {D.atlas.immersion y} < ENNReal.ofReal (1 / 16) :=
  D.atom_lt_sixteenth hQ hε y

example (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {K : Set D.atlas.manifold} (hK : IsCompact K) (k₀ : ℕ) :
    ∃ (n : ℕ) (F : Finset D.atlas.ι) (K₀ : ℕ) (P : CompactSmoothSubsurface D.atlas.manifold ∞),
      K ⊆ interior P.carrier ∧ k₀ ≤ K₀ ∧
      P.carrier ⊆ atlasExhaustion D.atlas Q n ∧
      P.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) ∧
      (∀ i ∈ F, D.tailIdx i ≤ K₀) ∧
      ∀ y ∈ P.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal (1 / 16) :=
  D.exists_compactSubsurface_for_lift hQ hε hK k₀

example (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    IsCompact (D.atlas.immersion ⁻¹' K) ∧
      ∃ P : CompactSmoothSubsurface D.atlas.manifold ∞,
        D.atlas.immersion ⁻¹' K ⊆ interior P.carrier := by
  obtain ⟨hc, _, _, _, P, hP, _⟩ := D.exists_compactSubsurface_preimage hQ hε hK hKQ 0
  exact ⟨hc, P, hP⟩

-- At the original threshold, excise only the finite set of centers in the
-- closed outer ball. Keep the chosen stage valid at all later diagonal indices.
example (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q
      (branchedConcentrationThreshold L) B)
    {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ) (k₀ : ℕ) :
    let centers := Q ∩ Metric.closedBall (0 : E) b
    let K := Metric.closedBall (0 : E) b \ ⋃ q ∈ centers, Metric.ball q (δ / 2)
    centers.Finite ∧ IsCompact K ∧ K ⊆ Qᶜ ∧ IsCompact (D.atlas.immersion ⁻¹' K) ∧
      ∃ (n : ℕ) (F : Finset D.atlas.ι) (K₀ : ℕ) (P : CompactSmoothSubsurface D.atlas.manifold ∞),
        D.atlas.immersion ⁻¹' K ⊆ interior P.carrier ∧
        P.carrier ⊆ atlasExhaustion D.atlas Q n ∧
        P.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) ∧
        (∀ k ≥ K₀, k₀ ≤ D.diag k ∧ ∀ i ∈ F, D.tailIdx i ≤ k) ∧
        ∀ y ∈ P.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal (1 / 16) := by
  intro centers K
  have hcenters : Q ∩ Metric.closedBall 0 b ⊆ centers := Subset.rfl
  obtain ⟨hc, hKQ, hp, n, F, K₀, P, hP, hk, hn, hF, htail, hatom⟩ :=
    D.exists_compactSubsurface_shell hQ (L := L) ⟨branchedConcentrationThreshold_pos L, le_rfl⟩
      hδ hcenters k₀
  exact ⟨(hQ.2.2.2.2.2.1 b hb).1, hc, hKQ, hp, n, F, K₀, P, hP, hn, hF,
    fun k hk' ↦ ⟨(hk.trans hk').trans (D.strictMono_diag.id_le k),
      fun i hi ↦ (htail i hi).trans hk'⟩, hatom⟩

assert_no_sorry exists_compactSmoothSubsurface_between
assert_no_sorry UnconditionalShrinkerAtlasData.atom_lt_sixteenth
assert_no_sorry UnconditionalShrinkerAtlasData.exists_compactSubsurface_for_lift
assert_no_sorry UnconditionalShrinkerAtlasData.exists_compactSubsurface_preimage
assert_no_sorry UnconditionalShrinkerAtlasData.exists_compactSubsurface_shell

end LeanGeometryTests.IlmanenAtlasCompactSubsurface
