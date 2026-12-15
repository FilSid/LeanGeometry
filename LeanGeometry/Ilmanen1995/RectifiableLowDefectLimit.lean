module

public import LeanGeometry.Ilmanen1995.FlatStationaryTangent
public import LeanGeometry.Ilmanen1995.StrongTangentProjectionPatches
import all LeanGeometry.Ilmanen1995.StrongTangentAreaDensity
import LeanGeometry.Ilmanen1995.WeakLimitHausdorffArea
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.Positivity

/-! # Rectifiability of the low-defect varifold limit

The normalized open-ball limit is the Radon–Nikodym derivative with
respect to Euclidean Hausdorff area. The same density gives the
coefficient of the full tangent plane and recovers the original
joint position–plane measure.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

private theorem measurable_normalized_ball_limit (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {θ : E → ℝ}
    (ht : ∀ x, Tendsto (fun r ↦ μ.real (Metric.ball x r) /
      (Real.pi * r^2)) (𝓝[>] 0) (𝓝 (θ x))) : Measurable θ := by
  apply measurable_of_tendsto_metrizable' (𝓝[>] (0:ℝ))
    (f := fun r x ↦ μ.real (Metric.ball x r) / (Real.pi * r^2))
  · intro r
    have h : MeasurableSet {p : E × E | dist p.2 p.1 < r} :=
      (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
    exact (measurable_measure_prodMk_left (ν := μ) h).ennreal_toReal.div_const _
  · exact tendsto_pi_nhds.mpr ht

private theorem mass_eq_withDensity_of_unit_area
    {μ ν : Measure E} [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (hac : μ ≪ ν) {θ : E → ℝ}
    (ht : ∀ x, Tendsto (fun r ↦ μ.real (Metric.ball x r) /
      (Real.pi * r^2)) (𝓝[>] 0) (𝓝 (θ x)))
    (hu : ∀ᵐ x ∂ν, Tendsto (fun r ↦ ν.real (Metric.ball x r) /
      (Real.pi * r^2)) (𝓝[>] 0) (𝓝 1)) :
    μ = ν.withDensity (fun x ↦ ENNReal.ofReal (θ x)) := by
  refine (Measure.withDensity_rnDeriv_eq μ ν hac).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [hu,Measure.support_mem_ae (μ := ν),Besicovitch.ae_tendsto_rnDeriv μ ν,
    Measure.rnDeriv_lt_top μ ν] with x hx hs hd hf
  have hr : Tendsto (fun r ↦ μ.real (Metric.ball x r) / ν.real (Metric.ball x r))
      (𝓝[>] 0) (𝓝 (θ x)) := by
    have h := (ht x).div hx one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hpos : 0 < r := hr
    exact div_div_div_cancel_right₀ (by positivity : Real.pi * r^2 ≠ 0) _ _
  have hy : Tendsto (fun r ↦ μ.real (Metric.ball x r) / ν.real (Metric.ball x r))
      (𝓝[>] 0) (𝓝 ((μ.rnDeriv ν x).toReal)) := by
    simpa only [measureReal_def,comp_def,ENNReal.toReal_div] using
      (ENNReal.tendsto_toReal hf.ne).comp (tendsto_ball_ratio_of_closedBall hs hd)
  rw [← tendsto_nhds_unique hy hr, ENNReal.ofReal_toReal hf.ne]

omit [SecondCountableTopology E] in
private theorem approximate_of_strong_unit_area {A : Set E} (hA : MeasurableSet A)
    {x : E} {P : SurfacePlane E} (ht : HasStrongSurfaceTangent A x P)
    (hu : Tendsto (fun r ↦ ((μHE[2] : Measure E).restrict A).real (Metric.ball x r) /
      (Real.pi * r^2)) (𝓝[>] 0) (𝓝 1)) :
    HasApproximateSurfaceTangent ((μHE[2] : Measure E).restrict A) x P := by
  refine ⟨⟨1/2,2, by norm_num,?_⟩,?_⟩
  · filter_upwards [hu.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
      hu.eventually_lt_const (by norm_num : (1:ℝ) < 2)] with r hl hh using ⟨hl.le,hh.le⟩
  intro ε hε
  obtain ⟨a,ha,hcone⟩ := Metric.eventually_nhds_iff.mp (ht ε hε)
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT ha] with r hr
  have he : {z ∈ Metric.ball x r | ε * ‖z-x‖ <
      ‖surfaceVarifoldNormalPosition (z-x,P)‖} ∩ A = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    exact hz.1.2.not_ge (hcone ((Metric.mem_ball.mp hz.1.1).trans hr.2) hz.2)
  rw [Measure.restrict_apply' hA,he,measure_empty,div_eq_mul_inv,zero_mul]

/-- The actual density and joint tangent field at scale one. The Borel
carrier `A` is allowed to omit a null part of the support, for instance
a crossing of two planes. Both normalized area limits use open balls.
The weight `θ` is real, with no assertion of integrality here. -/
@[expose] public def HasSurfaceTangentGraph (W : Measure (SurfaceVarifoldPoint E))
    (A : Set E) (θ : E → ℝ) (τ : A → SurfacePlane E) : Prop :=
  let μ := surfaceVarifoldMass W
  let ν := (μHE[2] : Measure E).restrict A
  let ιA : A → E := Subtype.val
  W.Regular ∧ MeasurableSet A ∧ Measurable θ ∧ Measurable τ ∧
  A ⊆ μ.support ∧ (∀ᵐ x ∂μ, x ∈ A) ∧
  IsCountablySurfaceRectifiable A ∧ IsCountablySurfaceRectifiable μ.support ∧
  ν = (μHE[2] : Measure E).restrict μ.support ∧ IsFiniteMeasureOnCompacts ν ∧
  (∀ x, 0 ≤ θ x ∧ (0 < θ x ↔ x ∈ μ.support) ∧
    Tendsto (fun r ↦ μ.real (Metric.ball x r) / (Real.pi * r^2)) (𝓝[>] 0) (𝓝 (θ x))) ∧
  (∀ y : A,
    (∀ P, HasStrongSurfaceTangent μ.support y.val P ↔ P = τ y) ∧
    VagueMeasureTendsto (fun r ↦ parabolicAreaRescale y.val r μ) (𝓝[>] 0)
      (ENNReal.ofReal (θ y) • (τ y).area) ∧
    VagueMeasureTendsto (fun r ↦ parabolicSurfaceVarifoldRescale y.val r W) (𝓝[>] 0)
      ((ENNReal.ofReal (θ y) • (τ y).area).map (fun z ↦ (z,τ y)))) ∧
  (∀ᵐ y : A ∂ν.comap ιA, HasApproximateSurfaceTangent ν (ιA y) (τ y) ∧
    Tendsto (fun r ↦ ν.real (Metric.ball (ιA y) r) / (Real.pi * r^2)) (𝓝[>] 0) (𝓝 1)) ∧
  μ = ν.withDensity (fun x ↦ ENNReal.ofReal (θ x)) ∧
  W = (((ν.withDensity (fun x ↦ ENNReal.ofReal (θ x))).comap ιA).map
    (fun y ↦ (ιA y,τ y)))

local notation "Plane" => ℝ × ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [T2Space M] [SecondCountableTopology M] [BorelSpace M]
    [IsManifold 𝓘(ℝ,Plane) (↑(⊤ : ℕ∞)) M]

set_option maxHeartbeats 1300000 in
/-- Local rectifiability of the weak static limit of the actual normalized
slices, in the sense of Ilmanen §2, p. 11. The spatial and joint limits
hold for all positive scales tending to zero. -/
public theorem exists_surfaceTangentGraph_of_vague_unit_defect
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W]
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hDef : ∀ R : ℝ, 0 < R →
      Tendsto (fun j ↦ (S j).defectLIntegral 1 R) atTop (𝓝 0))
    (hW : IsWeakStaticSurfaceShrinker W) :
    ∃ (A : Set E) (θ : E → ℝ) (τ : A → SurfacePlane E), HasSurfaceTangentGraph W A θ τ := by
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  obtain ⟨A,τ,hA,hτ,hsub,hfull,hunique,hgraph⟩ :=
    exists_measurable_strongTangent_of_vague_unit_defect S W hV hDef hW
  let ν := (μHE[2] : Measure E).restrict A
  let ιA : A → E := Subtype.val
  obtain ⟨hfin,hac⟩ := support_area_of_vague_unit_defect S W hV hDef
  have hν : ν = (μHE[2] : Measure E).restrict μ.support := by
    rw [show ν = (μHE[2] : Measure E).restrict A from rfl,
      ← Measure.restrict_restrict_of_subset (μ := μHE[2]) hsub]
    exact Measure.restrict_eq_self_of_ae_mem (hac.ae_le hfull)
  let : IsFiniteMeasureOnCompacts ν := hν.symm ▸ hfin
  have hμν : μ ≪ ν := by
    have h := hW.mass_absolutelyContinuous_area.restrict A
    rw [Measure.restrict_eq_self_of_ae_mem hfull] at h
    exact h
  have htan (y : A) : HasStrongSurfaceTangent A y.val (τ y) := by
    intro ε hε
    filter_upwards [(hunique y (τ y)).mpr rfl ε hε] with z hz hza using hz (hsub hza)
  have ht (x : E) (hx : x ∈ A) : ∃ P, HasStrongSurfaceTangent A x P :=
    ⟨_,htan ⟨x,hx⟩⟩
  have hrect := isCountablySurfaceRectifiable_of_strong_tangent hA ht
  have hsrect : IsCountablySurfaceRectifiable μ.support := by
    obtain ⟨ι,hι,D,f,K,hLip,hnull⟩ := hrect
    refine ⟨ι,hι,D,f,K,hLip,?_⟩
    rw [Set.sdiff_eq,inter_comm,← Measure.restrict_apply' Measure.isClosed_support.measurableSet,← hν]
    rw [show ν = (μHE[2] : Measure E).restrict A from rfl,Measure.restrict_apply' hA,inter_comm,← Set.sdiff_eq]
    exact hnull
  choose θ hθ0 hθ using exists_finite_weakStaticShrinker_areaDensity W hW
  have hpos (x : E) : 0 < θ x ↔ x ∈ μ.support := by
    constructor
    · intro hx
      rw [Measure.mem_support_iff_forall]
      intro U hU
      obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hU
      obtain ⟨s,hs,hlim⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hr)).and
        ((hθ x).eventually_const_lt hx)).exists
      have hs0 := (div_pos_iff_of_pos_right (mul_pos Real.pi_pos (sq_pos_of_pos hs.1))).mp hlim
      exact (ENNReal.toReal_pos_iff.mp hs0).1.trans_le
        (measure_mono ((Metric.ball_subset_ball hs.2.le).trans hrU))
    · intro hx
      obtain ⟨v,_,hv,hv'⟩ :=
        exists_positive_weakStaticShrinker_areaDensity_of_vague_unit_defect S W hV hDef hW hx
      rwa [tendsto_nhds_unique (hθ x) hv']
  have hu := ae_unit_area_density_of_strong_tangent hA ht
  have hw := mass_eq_withDensity_of_unit_area hμν hθ hu
  refine ⟨A,θ,τ,inferInstance,hA,measurable_normalized_ball_limit μ hθ,hτ,
    hsub,hfull,hrect,hsrect,hν,inferInstance,fun x ↦ ⟨hθ0 x,hpos x,hθ x⟩,?_,?_,hw,?_⟩
  · intro y
    have ht' := (hunique y (τ y)).mpr rfl
    have hp := (hpos y.val).mpr (hsub y.property)
    exact ⟨hunique y,ht'.vague_tendsto_area_of_weakStaticShrinker hW hp (hθ y),
      ht'.vague_tendsto_plane_of_weakStaticShrinker hW hp (hθ y)⟩
  · have he := MeasurableEmbedding.subtype_coe hA
    have heq : (ν.comap ιA).map ιA = ν := by
      rw [he.map_comap,Subtype.range_coe,show ν = (μHE[2] : Measure E).restrict A from rfl,
        Measure.restrict_restrict_of_subset Subset.rfl]
    have hsubunit : ∀ᵐ y : A ∂ν.comap ιA, Tendsto (fun r ↦ ν.real (Metric.ball (ιA y) r) /
        (Real.pi * r^2)) (𝓝[>] 0) (𝓝 1) := by
      refine ae_of_ae_map (f := ιA) (p := fun x ↦ Tendsto (fun r ↦
        ν.real (Metric.ball x r) / (Real.pi * r^2)) (𝓝[>] 0) (𝓝 1))
        he.measurable.aemeasurable ?_
      rw [heq]
      exact hu
    filter_upwards [hsubunit] with y hy
    exact ⟨approximate_of_strong_unit_area hA (htan y) hy,hy⟩
  · rw [← hw]
    exact hgraph

end LeanGeometry.Ilmanen1995
