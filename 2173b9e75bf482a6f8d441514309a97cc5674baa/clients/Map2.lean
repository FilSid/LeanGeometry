import TauCeti.Analysis.InnerProductSpace.RangeProjection

example {X E V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : X → E →L[ℝ] V} {b : X → V} {x : X}
    (hA : ContinuousAt A x) (hi : Function.Injective (A x)) (hb : ContinuousAt b x) :
    ContinuousAt (fun y ↦ Metric.infDist (b y) ((A y).range : Set V)) x := by
  simp_rw [← Submodule.dist_starProjection_eq_infDist]
  exact hb.dist ((hA.starProjection_range hi).clm_apply hb)
