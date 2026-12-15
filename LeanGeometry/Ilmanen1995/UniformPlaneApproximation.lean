module

public import LeanGeometry.Ilmanen1995.MovingPlaneLimits

/-! # Uniform bilateral flatness at a local density minimum -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

variable {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
  {θ : E → ℝ} {x : E}

/-- Bilateral approximation by a *single* plane in a compact window,
simultaneously with the joint measure tests. The neighborhood and
scale cutoff are common to all nearby centers on the support. -/
public theorem IsWeakStaticSurfaceShrinker.uniformly_flat_of_local_min
    (h : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ x ≤ θ y)
    (K : Set E) (hK : IsCompact K) (T : Finset (SurfaceVarifoldPoint E → ℝ))
    (hT : ∀ f ∈ T, Continuous f ∧ HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[(surfaceVarifoldMass W).support] x ×ˢ 𝓝[>] (0:ℝ), ∃ P : SurfacePlane E,
      let A := {v | z.1 + z.2 • v ∈ (surfaceVarifoldMass W).support}
      let B := {z | P.val z = z}
      K ∩ A ⊆ Metric.thickening ε B ∧ K ∩ B ⊆ Metric.thickening ε A ∧
        ∀ f ∈ T, |(∫ q, f q ∂parabolicSurfaceVarifoldRescale z.1 z.2 W) -
          ∫ q, f q ∂(ENNReal.ofReal (θ x) • P.markedArea)| < ε := by
  by_contra hn
  obtain ⟨u,hu,hu'⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hn).and_eventually (eventually_mem_set.mpr
      (prod_mem_prod (self_mem_nhdsWithin (s := (surfaceVarifoldMass W).support))
        (self_mem_nhdsWithin (s := Ioi (0:ℝ))))))
  have hp : Tendsto (fun i ↦ (u i).1) atTop (𝓝 x) :=
    (tendsto_fst.comp hu).mono_right nhdsWithin_le_nhds
  have hz : Tendsto (fun i ↦ (u i).2) atTop (𝓝 (0:ℝ)) :=
    (tendsto_snd.comp hu).mono_right nhdsWithin_le_nhds
  obtain ⟨φ,P,hφ,hv,ht⟩ := h.exists_moving_plane_subseq hθ hx hmin
    (fun i ↦ (hu' i).2.1) hp (fun i ↦ (hu' i).2.2) hz
  have htests : ∀ᶠ j in atTop, ∀ f ∈ T, |(∫ q, f q ∂parabolicSurfaceVarifoldRescale
      (u (φ j)).1 (u (φ j)).2 W) - ∫ q, f q ∂(ENNReal.ofReal (θ x) • P.markedArea)| < ε := by
    refine T.eventually_all.mpr fun f hf ↦ ?_
    simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.mp (hv f (hT f hf).1 (hT f hf).2) ε hε
  obtain ⟨j,⟨h1,h2⟩,h3⟩ := ((ht K hK ε hε).and htests).exists
  exact (hu' (φ j)).1 ⟨P,h1,h2,h3⟩

end LeanGeometry.Ilmanen1995
