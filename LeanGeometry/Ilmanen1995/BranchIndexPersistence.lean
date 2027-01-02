module

public import LeanGeometry.Ilmanen1995.AnnularDensity

/-! # Independence of the branch index from the cutoff

Two descriptions of a material end may use different base points and
outer radii. Agreement on just one punctured inner ball suffices, even
if the descriptions treat the centre differently.
-/

namespace LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Set MeasureTheory Metric Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (A : EmbeddedShrinkerChartAtlas E) {U V : Set A.manifold} {q : E}
    {a r L C ε : ℝ} {κ κ' : ℕ}

/-- Centre points carry no material area in any ambient dimension. -/
public theorem regionMeasure_singleton (U : Set A.manifold) (q : E) :
    A.regionMeasure U {q} = 0 := by
  apply withDensity_absolutelyContinuous
  have := Measure.nullSingletonClass_hausdorff E
    (show (0 : ℝ) < ((2:ℕ) : ℝ) by norm_num)
  rw [Measure.euclideanHausdorffMeasure_def,smul_apply,measure_singleton,smul_zero]

/-- Area ratios agree for all sufficiently small radii when the two
regions agree on a punctured neighbourhood in the same atlas. -/
public theorem regionDensityRatio_eventuallyEq (ha : 0 < a)
    (he : ∀ x ∈ A.immersion ⁻¹' (ball q a \ {q}), x ∈ U ↔ x ∈ V) :
    A.regionDensityRatio U q =ᶠ[𝓝[>] 0] A.regionDensityRatio V q := by
  filter_upwards [Ioc_mem_nhdsGT ha] with s hs
  have h : U ∩ A.immersion ⁻¹' (ball q s \ {q}) = V ∩ A.immersion ⁻¹' (ball q s \ {q}) := by
    ext x
    constructor
    · exact fun hx ↦ ⟨(he x ⟨ball_subset_ball hs.2 hx.2.1,hx.2.2⟩).mp hx.1,hx.2⟩
    · exact fun hx ↦ ⟨(he x ⟨ball_subset_ball hs.2 hx.2.1,hx.2.2⟩).mpr hx.1,hx.2⟩
  have hb : MeasurableSet (ball q s \ {q}) := measurableSet_ball.diff (measurableSet_singleton _)
  rw [regionDensityRatio,regionDensityRatio,
    ← measure_sdiff_null (s := ball q s) (A.regionMeasure_singleton U q),
    ← measure_sdiff_null (s := ball q s) (A.regionMeasure_singleton V q),
    A.regionMeasure_apply U hb,A.regionMeasure_apply V hb,h]

/-- In particular independently obtained integers at different outer
scales or error thresholds must be identical for this end. -/
public theorem region_index_eq (ha : 0 < a)
    (he : ∀ x ∈ A.immersion ⁻¹' (ball q a \ {q}), x ∈ U ↔ x ∈ V)
    (hu : Tendsto (A.regionDensityRatio U q) (𝓝[>] 0) (𝓝 (κ : ℝ)))
    (hv : Tendsto (A.regionDensityRatio V q) (𝓝[>] 0) (𝓝 (κ' : ℝ))) :
    κ = κ' := by
  exact Nat.cast_injective (R := ℝ)
    (tendsto_nhds_unique (hu.congr' (A.regionDensityRatio_eventuallyEq ha he)) hv)

/-- At a new scale use the index already obtained at the old scale
for both the inner mass estimates and the angular windings. -/
public theorem HasAnnularDensityIndex.at_index {A : EmbeddedShrinkerChartAtlas E}
    {U V : Set A.manifold} (h : A.HasAnnularDensityIndex q r L C ε U)
    (ha : 0 < a)
    (he : ∀ x ∈ A.immersion ⁻¹' (ball q a \ {q}), x ∈ U ↔ x ∈ V)
    (hv : Tendsto (A.regionDensityRatio V q) (𝓝[>] 0) (𝓝 (κ : ℝ))) :
    0 < κ ∧ (κ : ℝ) * Real.pi ≤ L ∧ A.regionMass U ≠ ⊤ ∧
    |(A.regionMass U).toReal - κ * Real.pi * (r / 2)^2| ≤ C * ε^2 * r^2 ∧
    Tendsto (A.regionDensityRatio U q) (𝓝[>] 0) (𝓝 (κ : ℝ)) ∧
    (∀ s ∈ Ioc 0 (r / 2),
      |(A.regionMeasure U (ball q s)).toReal - κ * Real.pi * s^2| ≤ C * ε^2 * (2*s)^2) ∧
    ∃ δ ∈ Icc 0 (C * ε^2), ∀ s ∈ Ioo 0 (r / 2),
      ∃ (γ : ℝ → A.manifold) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) (k : ℤ),
        k.natAbs = κ ∧ HasSliceWinding A.immersion (U ∩ A.immersion ⁻¹' sphere q s) q
          (sliceProjection e) s (2 * Real.pi) δ γ k := by
  obtain ⟨n,hn⟩ := h
  rwa [← A.region_index_eq ha he hn.2.2.2.2.1 hv]

end LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
