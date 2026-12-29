module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Completeness of an isometric covering

A Cauchy sequence upstairs projects to a converging sequence. Near its
limit, sufficiently short connecting paths stay over an evenly covered
neighborhood, so the entire tail belongs to a single sheet. The inverse
of this sheet gives the required limit upstairs.
-/

public section
namespace LeanGeometry.Kahler

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

private theorem complete_of_short_paths {X Y : Type*}
    [EMetricSpace X] [EMetricSpace Y] [CompleteSpace X] {p : Y → X}
    (hp : IsCoveringMap p)
    (hs : ∀ y z {r : ℝ≥0∞}, edist y z < r → ∃ γ : ℝ → Y,
      γ 0 = y ∧ γ 1 = z ∧ ContinuousOn γ (Icc 0 1) ∧
        ∀ t ∈ Icc 0 1, edist (p (γ t)) (p y) < r) :
    CompleteSpace Y := by
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hc : CauchySeq (p ∘ u) := by
    refine EMetric.cauchySeq_iff.mpr fun r hr ↦ ?_
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hu r hr
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    obtain ⟨γ, _, h, _, hγ⟩ := hs _ _ (hN n hn m hm)
    simpa only [Function.comp_apply, h] using hγ 1 (right_mem_Icc.mpr zero_le_one)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  have : Nonempty (p ⁻¹' {x}) := by
    obtain ⟨_, U, hU, ho, _, H, _⟩ := hp x
    obtain ⟨n, hn⟩ := (hx.eventually (ho.eventually_mem hU)).exists
    exact ⟨(H ⟨u n, hn⟩).2⟩
  have : DiscreteTopology (p ⁻¹' {x}) := (hp x).discreteTopology_fiber
  let e := (hp x).toTrivialization
  have he : x ∈ e.baseSet := (hp x).mem_toTrivialization_baseSet
  obtain ⟨r, hr, hsub⟩ := EMetric.mem_nhds_iff.mp (e.open_baseSet.mem_nhds he)
  have hhalf := ENNReal.half_pos hr.ne'
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hu (r / 2) hhalf
  obtain ⟨m, hm, hm'⟩ := ((eventually_ge_atTop N).and
    (EMetric.tendsto_nhds.mp hx (r / 2) hhalf)).exists
  let i := (e (u m)).2
  let f := fun a ↦ e.toOpenPartialHomeomorph.symm (a, i)
  have hf : ContinuousAt f x := e.continuousAt_symm_prodMk_left he
  refine ⟨f x, (hf.tendsto.comp hx).congr' ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨γ, h₀, h₁, hcγ, hγ⟩ := hs _ _ (hN m hm n hn)
  have hsrc : MapsTo γ (Icc 0 1) e.source := by
    intro t ht
    apply e.mem_source.mpr
    apply hsub
    exact (edist_triangle _ (p (u m)) _).trans_lt
      ((ENNReal.add_lt_add (hγ t ht) hm').trans_eq (ENNReal.add_halves r))
  have hconst := isPreconnected_Icc.constant
    (e.continuousOn_toFun.comp hcγ hsrc).snd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [Function.comp_apply, h₀, h₁] at hconst
  change e.toOpenPartialHomeomorph.symm (p (u n), (e (u m)).2) = u n
  change (e (u m)).2 = (e (u n)).2 at hconst
  rw [hconst]
  exact e.symm_apply_mk_proj (h₁ ▸ hsrc (right_mem_Icc.mpr zero_le_one))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T3Space X]
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T3Space Y]

/-- A smooth isometric covering of a complete Riemannian manifold is complete
for its own Riemannian length metric. -/
theorem completeSpace_of_isometric_cover
    {gX : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : X → Type _)}
    {gY : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : Y → Type _)}
    {p : Y → X} (hp : IsCoveringMap p) (hd : ContMDiff I I ∞ p)
    (hi : ∀ y (v w : TangentSpace I y),
      gY.inner y v w = gX.inner (p y) (mfderiv I I p y v) (mfderiv I I p y w))
    (hc : letI : RiemannianBundle (TangentSpace I : X → Type _) := ⟨gX.toRiemannianMetric⟩
          letI : IsContinuousRiemannianBundle E (TangentSpace I : X → Type _) :=
            ⟨⟨gX.inner, gX.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
          letI : EMetricSpace X := EMetricSpace.ofRiemannianMetric I X
          CompleteSpace X) :
    letI : RiemannianBundle (TangentSpace I : Y → Type _) := ⟨gY.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (TangentSpace I : Y → Type _) :=
      ⟨⟨gY.inner, gY.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : EMetricSpace Y := EMetricSpace.ofRiemannianMetric I Y
    CompleteSpace Y := by
  let : RiemannianBundle (TangentSpace I : X → Type _) := ⟨gX.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : X → Type _) :=
    ⟨⟨gX.inner, gX.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace X := EMetricSpace.ofRiemannianMetric I X
  let : CompleteSpace X := hc
  let : RiemannianBundle (TangentSpace I : Y → Type _) := ⟨gY.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : Y → Type _) :=
    ⟨⟨gY.inner, gY.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace Y := EMetricSpace.ofRiemannianMetric I Y
  refine complete_of_short_paths hp fun y z r hr ↦ ?_
  change riemannianEDist I y z < r at hr
  obtain ⟨γ, h₀, h₁, hγ, hlen, _, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
  refine ⟨γ, h₀, h₁, hγ.continuous.continuousOn, fun t ht ↦ ?_⟩
  rw [edist_comm]
  have hdγ : ContMDiff 𝓘(ℝ) I 1 (p ∘ γ) := (hd.of_le (by simp)).comp hγ
  have hd₀ : (p ∘ γ) 0 = p y := congrArg p h₀
  refine (riemannianEDist_le_pathELength hdγ.contMDiffOn hd₀ rfl ht.1).trans_lt ?_
  refine (pathELength_mono le_rfl ht.2).trans_lt (lt_of_eq_of_lt ?_ hlen)
  rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_congr
  intro s
  rw [mfderiv_comp_apply s (hd.mdifferentiable (by simp) _) (hγ.mdifferentiable one_ne_zero _),
    ← ofReal_norm, ← ofReal_norm, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  exact congrArg (fun a : ℝ ↦ ENNReal.ofReal (√a)) (hi _ _ _).symm

end LeanGeometry.Kahler
