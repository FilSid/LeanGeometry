module

public import LeanGeometry.Ilmanen1995.DilatedTangentGraph
public import LeanGeometry.Ilmanen1995.WeakDilationTimeIntegral

/-! # Spatial first variation and negative-time mass evolution

Pull the lifted integrands back to the measurable tangent graph.
Compactness of the plane factor gives local bounds even though the
plane field need not be continuous.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

private theorem integrableOn_tangent_graph
    {ν : Measure E} [IsFiniteMeasureOnCompacts ν] {p : E → SurfacePlane E}
    (hp : Measurable p) {K : Set E} (hK : IsCompact K)
    {f : SurfaceVarifoldPoint E → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x ↦ f (x,p x)) K ν := by
  have hm : Measurable (fun x ↦ (x,p x)) := measurable_id.prodMk hp
  obtain ⟨C,hC⟩ := (hK.prod isCompact_univ).exists_bound_of_continuousOn hf.continuousOn
  apply IntegrableOn.of_bound hK.measure_lt_top (hf.measurable.comp hm).aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
  exact hC _ ⟨hx,mem_univ _⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem lifted_normal_to_mark (t : ℝ) (q : SurfaceVarifoldPoint E) :
    q.2.val (weakShrinkerLiftedMeanCurvature t q) = 0 := by
  obtain ⟨L,_,hL⟩ := q.2.property
  rw [weakShrinkerLiftedMeanCurvature,surfaceVarifoldNormalPosition,map_smul,
    map_sub,← hL,Submodule.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem _),
    sub_self,smul_zero]

private theorem firstVariation_on_tangent_graph
    {W : Measure (SurfaceVarifoldPoint E)} {t : ℝ} (ht : t < 0)
    (hW : IsWeakStaticSurfaceShrinker W)
    {ν : Measure E} [IsFiniteMeasureOnCompacts ν] {p : E → SurfacePlane E}
    (hp : Measurable p) (hg : weakShrinkerDilatedVarifold W t = ν.map (fun x ↦ (x,p x)))
    (Y : E → E) (hY : ContDiff ℝ 1 Y) (hYc : HasCompactSupport Y) :
    let H (x : E) := weakShrinkerLiftedMeanCurvature t (x,p x)
    Integrable (fun x ↦ surfaceVarifoldDivergence Y (x,p x)) ν ∧
    Integrable (fun x ↦ ⟪H x,Y x⟫_ℝ) ν ∧
    (∫ x, surfaceVarifoldDivergence Y (x,p x) ∂ν) = -(∫ x, ⟪H x,Y x⟫_ℝ ∂ν) := by
  intro H
  have hm : Measurable (fun x ↦ (x,p x)) := measurable_id.prodMk hp
  have hD := continuous_surfaceVarifoldDivergence hY
  have hH : Continuous (weakShrinkerLiftedMeanCurvature (E := E) t) :=
    continuous_const.smul continuous_surfaceVarifoldNormalPosition
  have hdot : Continuous (fun q : SurfaceVarifoldPoint E ↦
      ⟪weakShrinkerLiftedMeanCurvature t q,Y q.1⟫_ℝ) :=
    hH.inner (hY.continuous.comp continuous_fst)
  refine ⟨?_,?_,?_⟩
  · refine (integrableOn_iff_integrable_of_support_subset ?_).mp
      (integrableOn_tangent_graph hp hYc hD)
    intro x hx
    by_contra hn
    exact hx (surfaceVarifoldDivergence_eq_zero_of_notMem_tsupport hn)
  · refine (integrableOn_iff_integrable_of_support_subset ?_).mp
      (integrableOn_tangent_graph hp hYc hdot)
    intro x hx
    by_contra hn
    have he : Y x = 0 := notMem_support.mp (fun h ↦ hn (subset_tsupport _ h))
    exact hx (by simp only [he,inner_zero_right])
  · have hv := surfaceVarifoldFirstVariation_weakShrinkerDilatedVarifold W hW ht hY hYc
    rw [hg,surfaceVarifoldFirstVariation,integral_map hm.aemeasurable hD.aestronglyMeasurable,
      integral_map hm.aemeasurable hdot.aestronglyMeasurable] at hv
    exact hv

private theorem mass_derivative_on_tangent_graph
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {t : ℝ} (ht : t < 0) (hW : IsWeakStaticSurfaceShrinker W)
    {ν : ℝ → Measure E} [IsFiniteMeasureOnCompacts (ν t)] {p : E → SurfacePlane E}
    (hp : Measurable p) (hg : weakShrinkerDilatedVarifold W t = (ν t).map (fun x ↦ (x,p x)))
    (hmass : ∀ s < 0, surfaceVarifoldMass (weakShrinkerDilatedVarifold W s) = ν s)
    (φ : E → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    let H (x : E) := weakShrinkerLiftedMeanCurvature t (x,p x)
    let R (x : E) := fderiv ℝ φ x (H x) - φ x * ‖H x‖^2
    Integrable R (ν t) ∧ HasDerivAt (fun s ↦ ∫ x, φ x ∂ν s) (∫ x, R x ∂ν t) t := by
  intro H R
  have hm : Measurable (fun x ↦ (x,p x)) := measurable_id.prodMk hp
  have hH : Continuous (weakShrinkerLiftedMeanCurvature (E := E) t) :=
    continuous_const.smul continuous_surfaceVarifoldNormalPosition
  have hR : Continuous (fun q : SurfaceVarifoldPoint E ↦
      fderiv ℝ φ q.1 (weakShrinkerLiftedMeanCurvature t q) -
        φ q.1 * ‖weakShrinkerLiftedMeanCurvature t q‖^2) :=
    (((hφ.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply hH).sub
      ((hφ.continuous.comp continuous_fst).mul (hH.norm.pow 2))
  constructor
  · refine (integrableOn_iff_integrable_of_support_subset ?_).mp
      (integrableOn_tangent_graph hp hφc hR)
    intro x hx
    by_contra hn
    have he : φ x = 0 := notMem_support.mp (fun h ↦ hn (subset_tsupport _ h))
    exact hx (by simp [R,he,fderiv_of_notMem_tsupport ℝ hn])
  · have hd := hasDerivAt_weakShrinkerDilatedVarifold_mass W hW ht hφ hφc
    rw [hg,integral_map hm.aemeasurable hR.aestronglyMeasurable] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs
    rw [hmass s hs]

/-- Spatial form of the geometric identities in §2 (15)–(16).
At every negative time the field `P` gives the actual area tangents
and marks. The normal H is a function on space with locally integrable
square norm. The time derivative is for every signed spatial C¹ test. -/
@[expose] public def HasRectifiableShrinkerEvolution (W : Measure (SurfaceVarifoldPoint E))
    (ν : ℝ → Measure E) (θ : E → ℝ) (P : ℝ → E → SurfacePlane E) : Prop :=
  Measurable (uncurry P) ∧ ∀ t < 0,
    let V := weakShrinkerDilatedVarifold W t
    let H (x : E) := weakShrinkerLiftedMeanCurvature t (x,P t x)
    (ν t).Regular ∧ surfaceVarifoldMass V = ν t ∧ V = (ν t).map (fun x ↦ (x,P t x)) ∧
    (∀ᵐ x ∂ν t, let b := θ ((Real.sqrt (-t))⁻¹ • x)
                0 < b ∧
                VagueMeasureTendsto (fun r ↦ parabolicAreaRescale x r (ν t)) (𝓝[>] 0)
                  (ENNReal.ofReal b • (P t x).area) ∧
                VagueMeasureTendsto (fun r ↦ parabolicSurfaceVarifoldRescale x r V)
                  (𝓝[>] 0) ((ENNReal.ofReal b • (P t x).area).map (fun z ↦ (z,P t x)))) ∧
    Measurable H ∧ (∀ x, (P t x).val (H x) = 0) ∧
    (∀ K : Set E, IsCompact K → IntegrableOn (fun x ↦ ‖H x‖^2) K (ν t)) ∧
    (∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y →
      Integrable (fun x ↦ surfaceVarifoldDivergence Y (x,P t x)) (ν t) ∧
      Integrable (fun x ↦ ⟪H x,Y x⟫_ℝ) (ν t) ∧
      (∫ x, surfaceVarifoldDivergence Y (x,P t x) ∂ν t) = -(∫ x, ⟪H x,Y x⟫_ℝ ∂ν t)) ∧
    ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      let R (x : E) := fderiv ℝ φ x (H x) - φ x * ‖H x‖^2
      Integrable R (ν t) ∧ HasDerivAt (fun s ↦ ∫ x, φ x ∂ν s) (∫ x, R x ∂ν t) t

/-- The geometric first variation and signed mass evolution descend
from the joint shrinker to its spatial weight, with no prescribed H. -/
public theorem HasSurfaceTangentGraph.exists_rectifiableShrinkerEvolution
    [Nonempty (SurfacePlane E)]
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    (hg : HasSurfaceTangentGraph W A θ τ) (hW : IsWeakStaticSurfaceShrinker W)
    {ν : ℝ → Measure E}
    (hmass : ∀ s < 0, surfaceVarifoldMass (weakShrinkerDilatedVarifold W s) = ν s) :
    ∃ P, HasRectifiableShrinkerEvolution W ν θ P := by
  let : W.Regular := hg.1
  obtain ⟨P,hP,htan⟩ := hg.exists_dilated_tangent_field
  refine ⟨P,hP,?_⟩
  intro t ht V H
  let : IsFiniteMeasureOnCompacts V :=
    isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale 0
      (inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr ht))) W
  let : IsFiniteMeasureOnCompacts (ν t) := by
    rw [← hmass t ht]
    exact isFiniteMeasureOnCompacts_surfaceVarifoldMass V
  have hp : Measurable (P t) := hP.comp (measurable_const.prodMk measurable_id)
  have hH : Continuous (weakShrinkerLiftedMeanCurvature (E := E) t) :=
    continuous_const.smul continuous_surfaceVarifoldNormalPosition
  obtain ⟨hgraph,hlim⟩ := htan t ht
  rw [hmass t ht] at hgraph hlim
  exact ⟨inferInstance,hmass t ht,hgraph,hlim,
    hH.measurable.comp (measurable_id.prodMk hp),fun x ↦ lifted_normal_to_mark t (x,P t x),
    fun _ hK ↦ integrableOn_tangent_graph hp hK (hH.norm.pow 2),
    firstVariation_on_tangent_graph ht hW hp hgraph,
    mass_derivative_on_tangent_graph ht hW hp hgraph hmass⟩

/-- The interval form of (16) in space, with equality for each signed
compactly supported spatial test. No choice of representative of H or
the tangent field at exceptional points enters the time integral. -/
public theorem HasRectifiableShrinkerEvolution.intervalIntegral_mass
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {ν : ℝ → Measure E} {θ : E → ℝ} {P : ℝ → E → SurfacePlane E}
    (he : HasRectifiableShrinkerEvolution W ν θ P) (hW : IsWeakStaticSurfaceShrinker W)
    {u v : ℝ} (huv : u ≤ v) (hv : v < 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    let H (s : ℝ) (x : E) := weakShrinkerLiftedMeanCurvature s (x,P s x)
    let R (s : ℝ) := ∫ x, fderiv ℝ φ x (H s x) - φ x * ‖H s x‖^2 ∂ν s
    ContinuousOn R (Icc u v) ∧ IntervalIntegrable R volume u v ∧
      (∫ x, φ x ∂ν v) = (∫ x, φ x ∂ν u) + ∫ s in u..v, R s := by
  intro H R
  let A (s : ℝ) := ∫ x, φ x ∂ν s
  have hA (s : ℝ) (hs : s < 0) : HasDerivAt A (R s) s := by
    obtain ⟨_,_,_,_,_,_,_,_,hd⟩ := he.2 s hs
    exact (hd φ hφ hφc).2
  have hc : ContinuousOn R (Icc u v) := by
    refine (continuousOn_weakShrinkerDilatedVarifold_mass_rate W hW hv hφ hφc).congr ?_
    intro s hs
    have hs0 := hs.2.trans_lt hv
    have hd := hasDerivAt_weakShrinkerDilatedVarifold_mass W hW hs0 hφ hφc
    refine (hA s hs0).unique (hd.congr_of_eventuallyEq ?_)
    filter_upwards [gt_mem_nhds hs0] with w hw
    simp only [A,(he.2 w hw).2.1]
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) huv
  have hAc : ContinuousOn A (Icc u v) :=
    fun s hs ↦ (hA s (hs.2.trans_lt hv)).continuousAt.continuousWithinAt
  refine ⟨hc,hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hAc
    (fun s hs ↦ hA s (hs.2.trans hv)) hi,add_sub_cancel]

end LeanGeometry.Ilmanen1995
