module

public import LeanGeometry.Ilmanen1995.RayHitBound
public import LeanGeometry.Ilmanen1995.SheetCenterGraph
public import LeanGeometry.Ilmanen1995.PlaneSheetChord
public import LeanGeometry.Ilmanen1995.UniformSheetEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Ray counting using the prescribed-scale unit sheets

Near a common center, the fixed-radius graphical patches control all
short chords of a given sheet. The same decomposition gives the exact
ambient fiber multiplicity. Neither label assignment nor injectivity of
the immersed surface is a premise.
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Metric Function Set Topology
open scoped Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m n : ℕ} {q p : E} {s r d α u δ : ℝ} {P : Submodule ℝ E}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ}

section

variable {η ε : ℝ} {A : Set E} {τ : A → SurfacePlane E}

/-- The prescribed center graph bounds chords of the full sheet support
inside the smaller ball, including at crossings with other sheets. -/
public theorem HasLocalUnitSheets.hasSheetChord
    (hc : HasLocalUnitSheets W θ p r η V) (hg : HasSurfaceTangentGraph W A θ τ)
    (hη : 0 < η) (j : Fin m) (hdim : Module.finrank ℝ E = 3)
    (hsmall : r * (‖p‖ + r) ≤ ε) (hε : ε ≤ 1/1024)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/512)
    (herr : ε ^ 2 + 2048 * (324 * (η + ε / 128)) ≤ δ ^ 2)
    (hq : q ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (r/8)) :
    HasSheetChord (surfaceVarifoldMass (V j)).support q (r / 102400) := by
  obtain ⟨e, u, hx, h0, hu, _, hb, _, hS⟩ :=
    hc.prescribed_center_graph hg hη j hdim hsmall hε hδ hδ' herr hq
  have hr := hc.1
  exact hasSheetChord_of_frameGraphParam e (by positivity) hx (hu.1.of_le (by norm_num))
    h0 hb hS

end

namespace UnconditionalShrinkerAtlasData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] {S : ℕ → ProperImmersedSurfaceSlice M E}
    {ν : ℝ → Measure E} {Q : Set E} (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

/-- On a ball carrying a quantitative unit-sheet decomposition, any one
ray meets a thin almost horizontal material level in at most `m²` points.
There is no requirement that the unit sheets avoid each other. -/
public theorem card_le_sq_of_sheet_ray_hits
    (hW : surfaceVarifoldMass W = ν (-1))
    (hc : HasUniformSheetEstimates S W θ p u r δ V) (hu : 0 < u) (hδ : δ ≤ 1/2)
    (e : P ≃ₗᵢ[ℝ] ℂ) {f : Fin n → D.atlas.manifold} (hf : Injective f)
    (hs : 0 < s) (hd : d ≤ s / 8) (hr : 4 * d < r / 102400 / 2)
    (hmem : ∀ i, D.atlas.immersion (f i) ∈ ball p (r/32))
    (hsph : ∀ i, ‖D.atlas.immersion (f i) - q‖ = s)
    (hn : ∀ i, ‖Pᗮ.starProjection (D.atlas.immersion (f i) - q)‖ ≤ d)
    (ht : ∀ i, ‖Pᗮ.starProjection -
      (TauCeti.normalSubspace IP D.atlas.immersion (f i)).starProjection‖ ≤ 1 / 8)
    (hray : ∀ i, let z := sliceProjection e (D.atlas.immersion (f i) - q)
      (‖z‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = z) :
    n ≤ m ^ 2 := by
  have hi (i) : D.atlas.immersion (f i) ∈ ball p r :=
    ball_subset_ball (by linarith [hc.1.1] : r / 32 ≤ r) (hmem i)
  rw [sq]
  refine D.atlas.card_le_of_ray_hits (S := fun j ↦ (surfaceVarifoldMass (V j)).support)
    e hf hs hd hr hsph hn ht hray (fun j ↦ Measure.isClosed_support) ?_ ?_ ?_
  · intro i
    filter_upwards [isOpen_ball.mem_nhds (hi i)] with z hz hy
    rw [D.range_eq, ← hW] at hy
    exact (hc.1.2.2.2 z hz).1.mp hy.1
  · intro i j h
    obtain ⟨L,H,hgraph⟩ := (hc.2.2 j).2 _ ⟨h,hmem i⟩
    exact hgraph.hasSheetChord hu (by linarith [hc.1.1]) hδ
  · intro i
    let z := D.atlas.immersion (f i)
    have hz : z ∈ (ν (-1)).support \ Q := D.range_eq ▸ (mem_range_self (f := D.atlas.immersion) (f i))
    obtain ⟨hfin, hcard⟩ := D.atlas.fiber_multiplicity_eq_density (D.fiber_finite z hz)
      (D.fiber_mult z hz)
    refine ⟨hfin, ?_⟩
    have hmult := (hc.1.2.2.2 z (hi i)).2 (hW.symm ▸ hz.1)
    rw [hmult] at hcard
    have he := Nat.cast_injective (R := ℝ) hcard
    have hle := Nat.card_le_card_of_injective
      (Subtype.val : {j // z ∈ (surfaceVarifoldMass (V j)).support} → Fin m) Subtype.val_injective
    rw [Nat.card_fin] at hle
    exact he.le.trans hle

end UnconditionalShrinkerAtlasData
end LeanGeometry.Ilmanen1995
