module

import TauCeti.Analysis.InnerProductSpace.RangeProjection

variable {X E W V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {A : X → E →L[ℝ] V} {b : X → V} {x : X}

theorem precomp_range (T : E →L[ℝ] V) (S : W →L[ℝ] E) (hs : Function.Surjective S) :
    (T.comp S).range = T.range :=
  LinearMap.range_comp_of_range_eq_top T.toLinearMap
    ((LinearMap.range_eq_top (f := S.toLinearMap)).mpr hs)

theorem residual_continuous [FiniteDimensional ℝ E]
    (hA : ContinuousAt A x) (hi : Function.Injective (A x))
    (hb : ContinuousAt b x) (S : X → W →L[ℝ] E) (hs : ∀ y, Function.Surjective (S y)) :
    ContinuousAt (fun y ↦ Metric.infDist (b y) (((A y).comp (S y)).range : Set V)) x := by
  simp_rw [fun y ↦ precomp_range (A y) (S y) (hs y)]
  simp_rw [← Submodule.dist_starProjection_eq_infDist]
  exact hb.dist ((hA.starProjection_range hi).clm_apply hb)

theorem redundant_parameters :
    let S := ContinuousLinearMap.fst ℝ ℝ ℝ
    Function.Surjective S ∧ ¬ Function.Injective S := by
  intro S
  constructor
  · exact fun x ↦ ⟨(x, 0), rfl⟩
  · intro hi
    have h := hi (a₁ := ((0, 0) : ℝ × ℝ)) (a₂ := (0, 1)) rfl
    exact zero_ne_one (congrArg Prod.snd h)

#print axioms precomp_range
#print axioms residual_continuous
#print axioms redundant_parameters
