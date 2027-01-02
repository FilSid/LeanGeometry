module

public import LeanGeometry.Ilmanen1995.AtlasGenusTransfer
public import LeanGeometry.Ilmanen1995.BlowupChartAtlasOverlap
public import LeanGeometry.Ilmanen1995.ConcentrationThreshold
import LeanGeometry.Ilmanen1995.RegularComplementaryCut
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.Sard.Basic
import Mathlib.Tactic.NormNum

/-! # Compact neighbourhoods for lifting a regular band

A regular sublevel of a smooth separator contains a given compact set in its
interior. On the original shrinker atlas this gives a finite cover, a common
lower bound for the diagonal index and the atom bound used for normal lifts.
-/

namespace LeanGeometry.Ilmanen1995

open Function Set MeasureTheory Topology TauCeti
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- A compact set in a smooth surface lies in the interior of a compact
smooth subsurface inside any prescribed open neighbourhood. -/
public theorem exists_compactSmoothSubsurface_between
    {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace Plane X] [IsManifold IP ∞ X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ P : CompactSmoothSubsurface X ∞, K ⊆ interior P.carrier ∧ P.carrier ⊆ U := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace Plane X
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f, hf₀, hf₁, _⟩ := exists_contMDiffMap_zero_one_of_isClosed IP (n := ⊤)
    hK.isClosed isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKL)
  have hf : ContMDiff IP IR ∞ f := f.contMDiff
  obtain ⟨r, hr, hreg⟩ := (hf.dense_isRegularValue (by simp)).inter_open_nonempty
    (Ioo (0 : ℝ) 1) isOpen_Ioo (Set.nonempty_Ioo.mpr zero_lt_one)
  have hsub : {x | f x ≤ r} ⊆ L := by
    intro x hx
    by_contra h
    have he : f x = 1 := hf₁ (fun hxL ↦ h (interior_subset hxL))
    exact hr.2.not_ge (he ▸ (show f x ≤ r from hx))
  obtain ⟨P, hP, _⟩ := exists_compactSmoothSubsurface_of_isCompact_regular_sublevel
    (by simp) hf (hL.of_isClosed_subset (isClosed_le hf.continuous continuous_const) hsub)
    (fun x hx ↦ isRegularPoint_iff_mvfderiv_ne_zero.mp (isRegularValue_iff.mp hreg x hx))
  refine ⟨P, ?_⟩
  rw [hP]
  refine ⟨?_, hsub.trans hLU⟩
  have ho : IsOpen {x | f x < r} := isOpen_lt hf.continuous continuous_const
  have hle : {x | f x < r} ⊆ {x | f x ≤ r} := fun x hx ↦ (show f x < r from hx).le
  exact Subset.trans (fun x hx ↦ (show f x = 0 from hf₀ hx).trans_lt hr.1)
    (ho.subset_interior_iff.mpr hle)

namespace UnconditionalShrinkerAtlasData

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {Λ : Measure E} {B : ℝ → ℝ} {ε L : ℝ}

/-- On the regular atlas the squared concentration threshold bounds each atom
strictly from above. This applies also at the specified branched threshold. -/
public theorem atom_lt_sixteenth
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L)) (y : D.atlas.manifold) :
    Λ {D.atlas.immersion y} < ENNReal.ofReal (1 / 16) := by
  have hy : D.atlas.immersion y ∉ Q :=
    (D.range_eq.subset (mem_range_self y)).2
  have ha : Λ {D.atlas.immersion y} < ENNReal.ofReal (ε ^ 2) :=
    lt_of_not_ge fun h ↦ hy (hQ.1.symm.subset h)
  have hbound : (branchedConcentrationThreshold L) ^ 2 ≤ 1 / 16 := by
    rw [branchedConcentrationThreshold, Real.sq_sqrt']
    exact max_le ((min_le_left _ _).trans (by norm_num)) (by norm_num)
  exact ha.trans_le
    (ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hε.1.le hε.2 2).trans hbound))

/-- Prepare a compact smooth neighbourhood and all chart and atom bounds
for a lift taken after an arbitrary prescribed index on the given diagonal. -/
public theorem exists_compactSubsurface_for_lift
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {K : Set D.atlas.manifold} (hK : IsCompact K) (k₀ : ℕ) :
    ∃ (n : ℕ) (F : Finset D.atlas.ι) (K₀ : ℕ) (P : CompactSmoothSubsurface D.atlas.manifold ∞),
      K ⊆ interior P.carrier ∧ k₀ ≤ K₀ ∧
      P.carrier ⊆ atlasExhaustion D.atlas Q n ∧
      P.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) ∧
      (∀ i ∈ F, D.tailIdx i ≤ K₀) ∧
      ∀ y ∈ P.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal (1 / 16) := by
  obtain ⟨P, hKP, _⟩ := exists_compactSmoothSubsurface_between hK isOpen_univ (subset_univ _)
  obtain ⟨n, F, hn, hF⟩ := exists_exhaustion_stage_and_finset_cover D.atlas
    hQ.2.2.2.1 (fun R hR ↦ (hQ.2.2.2.2.2.1 R hR).1)
    (fun y ↦ (D.range_eq.subset (mem_range_self y)).2) P
  exact ⟨n, F, max k₀ (F.sup D.tailIdx), P, hKP, le_max_left _ _, hn, hF,
    fun _ hi ↦ (Finset.le_sup hi).trans (le_max_right _ _),
    fun y _ ↦ D.atom_lt_sixteenth hQ hε y⟩

/-- Apply properness away from the concentration set to lift an ambient compact
set on the canonical real plane atlas. -/
public theorem exists_compactSubsurface_preimage
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) (k₀ : ℕ) :
    IsCompact (D.atlas.immersion ⁻¹' K) ∧
    ∃ (n : ℕ) (F : Finset D.atlas.ι) (K₀ : ℕ) (P : CompactSmoothSubsurface D.atlas.manifold ∞),
      D.atlas.immersion ⁻¹' K ⊆ interior P.carrier ∧ k₀ ≤ K₀ ∧
      P.carrier ⊆ atlasExhaustion D.atlas Q n ∧
      P.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) ∧
      (∀ i ∈ F, D.tailIdx i ≤ K₀) ∧
      ∀ y ∈ P.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal (1 / 16) := by
  have hc := D.isCompact_preimage K hK hKQ
  exact ⟨hc, D.exists_compactSubsurface_for_lift hQ hε hc k₀⟩

/-- A closed outer ball with open half-radius holes gives a compact band.
Any center set covering the relevant concentration points suffices. -/
public theorem exists_compactSubsurface_shell
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {b δ : ℝ} {centers : Set E} (hδ : 0 < δ)
    (hcenters : Q ∩ Metric.closedBall 0 b ⊆ centers) (k₀ : ℕ) :
    let K := Metric.closedBall (0 : E) b \ ⋃ q ∈ centers, Metric.ball q (δ / 2)
    IsCompact K ∧ K ⊆ Qᶜ ∧ IsCompact (D.atlas.immersion ⁻¹' K) ∧
    ∃ (n : ℕ) (F : Finset D.atlas.ι) (K₀ : ℕ) (P : CompactSmoothSubsurface D.atlas.manifold ∞),
      D.atlas.immersion ⁻¹' K ⊆ interior P.carrier ∧ k₀ ≤ K₀ ∧
      P.carrier ⊆ atlasExhaustion D.atlas Q n ∧
      P.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) ∧
      (∀ i ∈ F, D.tailIdx i ≤ K₀) ∧
      ∀ y ∈ P.carrier, Λ {D.atlas.immersion y} < ENNReal.ofReal (1 / 16) := by
  intro K
  have hK : IsCompact K :=
    (isCompact_closedBall 0 b).diff (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
  have hKQ : K ⊆ Qᶜ := fun x hx hxQ ↦
    hx.2 (mem_iUnion₂.mpr ⟨x, hcenters ⟨hxQ, hx.1⟩, Metric.mem_ball_self (half_pos hδ)⟩)
  exact ⟨hK, hKQ, D.exists_compactSubsurface_preimage hQ hε hK hKQ k₀⟩

end UnconditionalShrinkerAtlasData

end LeanGeometry.Ilmanen1995
