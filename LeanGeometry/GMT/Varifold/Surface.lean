module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Maps.Proper.Basic

/-! # Two-dimensional varifolds and their spatial mass -/

namespace LeanGeometry.Ilmanen1995

open Function InnerProductSpace MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An unoriented two-plane, in the operator-norm model of the Grassmannian.
The image of its orthogonal projection is the underlying plane. -/
public abbrev SurfacePlane (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :=
  {P : E →L[ℝ] E // ∃ K : Submodule ℝ E, Module.finrank ℝ K = 2 ∧ K.starProjection = P}

public noncomputable instance : MeasurableSpace (SurfacePlane E) := borel _

public instance : BorelSpace (SurfacePlane E) := ⟨rfl⟩

/-- The orthogonal projection onto a two-dimensional subspace. -/
@[expose] public noncomputable def SurfacePlane.ofSubmodule
    (K : Submodule ℝ E) (hK : Module.finrank ℝ K = 2) : SurfacePlane E :=
  ⟨K.starProjection, K, hK, rfl⟩

private noncomputable def frameProjection (v : Fin 2 → E) : E →L[ℝ] E :=
  ∑ i, rankOne ℝ (v i) (v i)

omit [FiniteDimensional ℝ E] in
private theorem continuous_frameProjection : Continuous (frameProjection : (Fin 2 → E) → _) := by
  have h (i : Fin 2) : Continuous (fun v : Fin 2 → E ↦ rankOne ℝ (v i) (v i)) :=
    ((rankOne ℝ).continuous.comp (continuous_apply i)).clm_apply (continuous_apply i)
  unfold frameProjection
  rw [show (fun v : Fin 2 → E ↦ ∑ i, rankOne ℝ (v i) (v i)) =
    (fun v : Fin 2 → E ↦ rankOne ℝ (v 0) (v 0)) +
      (fun v : Fin 2 → E ↦ rankOne ℝ (v 1) (v 1)) from
    funext fun v ↦ by rw [Fin.sum_univ_two]; rfl]
  exact (h 0).add (h 1)

private theorem frameProjection_eq_starProjection {v : Fin 2 → E} (hv : Orthonormal ℝ v) :
    frameProjection v = (Submodule.span ℝ (range v)).starProjection := by
  ext z
  let U := Submodule.span ℝ (range v)
  let w := ∑ i, ⟪v i, z⟫_ℝ • v i
  have hw : w ∈ U := U.sum_mem (fun i _ ↦ U.smul_mem _ (Submodule.subset_span (mem_range_self i)))
  have hperp : z - w ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal']
    intro x hx
    have hker : range v ⊆ LinearMap.ker (innerSL ℝ (z - w)).toLinearMap := by
      rintro _ ⟨i, rfl⟩
      change ⟪z - w, v i⟫_ℝ = 0
      rw [real_inner_comm (v i) (z - w), inner_sub_right, hv.inner_right_fintype, sub_self]
    exact (Submodule.span_le.mpr hker) hx
  simpa only [frameProjection, sum_apply, rankOne_apply, ← show
    (∑ i, ⟪v i, z⟫_ℝ • v i) = w from rfl] using
    (U.eq_starProjection_of_mem_orthogonal hw hperp).symm

private theorem isCompact_orthonormalFrames : IsCompact {v : Fin 2 → E | Orthonormal ℝ v} := by
  have hEq : {v : Fin 2 → E | Orthonormal ℝ v} =
      ⋂ i : Fin 2, ⋂ j : Fin 2, {v | ⟪v i, v j⟫_ℝ = if i = j then 1 else 0} := by
    ext v
    simp only [mem_ofPred_eq, mem_iInter, orthonormal_iff_ite]
  have hClosed : IsClosed {v : Fin 2 → E | Orthonormal ℝ v} := by
    rw [hEq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  have hBound : {v : Fin 2 → E | Orthonormal ℝ v} ⊆
      {v | ∀ i, v i ∈ Metric.closedBall (0 : E) 1} := by
    intro v hv i
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((show Orthonormal ℝ v from hv).norm_eq_one i).le
  exact (isCompact_pi_infinite (fun _ : Fin 2 ↦ isCompact_closedBall (0 : E) 1)).of_isClosed_subset hClosed hBound

/-- The projection model has the compact Grassmannian topology. It is the
continuous image of the compact space of orthonormal two-frames. -/
public instance instCompactSpaceSurfacePlane : CompactSpace (SurfacePlane E) := by
  have hImage : {P : E →L[ℝ] E | ∃ U : Submodule ℝ E,
      Module.finrank ℝ U = 2 ∧ U.starProjection = P} =
      frameProjection '' {v : Fin 2 → E | Orthonormal ℝ v} := by
    ext P
    constructor
    · rintro ⟨U,hU,rfl⟩
      let b := (stdOrthonormalBasis ℝ U).reindex (finCongr hU)
      refine ⟨fun i ↦ (b i : E), ?_, b.starProjection_eq_sum_rankOne.symm⟩
      exact Orthonormal.comp_linearIsometry b.orthonormal U.subtypeₗᵢ
    · rintro ⟨v,hv,rfl⟩
      refine ⟨Submodule.span ℝ (range v), ?_, (frameProjection_eq_starProjection hv).symm⟩
      simp only [finrank_span_eq_card (show Orthonormal ℝ v from hv).linearIndependent,
        Fintype.card_fin]
  exact isCompact_iff_compactSpace.mp <|
    (congrArg IsCompact hImage).mpr (isCompact_orthonormalFrames.image continuous_frameProjection)

/-- The spatial and tangent-plane coordinates of a two-dimensional varifold. -/
public abbrev SurfaceVarifoldPoint (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] := E × SurfacePlane E

/-- The normal displacement from the origin on the position–plane carrier. -/
@[expose] public def surfaceVarifoldNormalPosition (q : SurfaceVarifoldPoint E) : E :=
  q.1 - q.2.val q.1

public theorem continuous_surfaceVarifoldNormalPosition :
    Continuous (surfaceVarifoldNormalPosition (E := E)) :=
  continuous_fst.sub ((continuous_subtype_val.comp continuous_snd).clm_apply continuous_fst)

public theorem norm_surfaceVarifoldNormalPosition_le (q : SurfaceVarifoldPoint E) :
    ‖surfaceVarifoldNormalPosition q‖ ≤ ‖q.1‖ := by
  obtain ⟨L, -, hL⟩ := q.2.property
  change ‖q.1 - q.2.val q.1‖ ≤ ‖q.1‖
  rw [← hL, ← L.starProjection_orthogonal_val]
  exact Lᗮ.norm_starProjection_apply_le _

variable [MeasurableSpace E] {M : Type*} [MeasurableSpace M]

/-- Push forward the material area by both position and its tangent plane.
Distinct material points on the same image sheet are counted separately. -/
@[expose] public noncomputable def materialSurfaceVarifold
    (μ : Measure M) (F : M → E) (G : M → SurfacePlane E) :
    Measure (SurfaceVarifoldPoint E) :=
  μ.map (fun x ↦ (F x, G x))

/-- Spatial mass is the first marginal of the varifold measure. -/
@[expose] public noncomputable def surfaceVarifoldMass
    (V : Measure (SurfaceVarifoldPoint E)) : Measure E :=
  V.map Prod.fst

/-- The spatial mass is the position pushforward of the same material area. -/
public theorem surfaceVarifoldMass_materialSurfaceVarifold
    (μ : Measure M) {F : M → E} {G : M → SurfacePlane E}
    (hF : Measurable F) (hG : Measurable G) :
    surfaceVarifoldMass (materialSurfaceVarifold μ F G) = μ.map F := by
  rw [surfaceVarifoldMass, materialSurfaceVarifold,
    Measure.map_map measurable_fst (hF.prodMk hG)]
  rfl

/-- Disjoint material contributions on the same target add as measures. -/
public theorem materialSurfaceVarifold_add
    (μ ν : Measure M) {F : M → E} {G : M → SurfacePlane E}
    (hF : Measurable F) (hG : Measurable G) :
    materialSurfaceVarifold (μ + ν) F G =
      materialSurfaceVarifold μ F G + materialSurfaceVarifold ν F G :=
  Measure.map_add μ ν (hF.prodMk hG)

/-- A proper immersion with area finite on compacts induces a varifold
that is finite on compact subsets of position and tangent plane. -/
public theorem isFiniteMeasureOnCompacts_materialSurfaceVarifold
    [TopologicalSpace M] [BorelSpace E]
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] {F : M → E} {G : M → SurfacePlane E}
    (hF : IsProperMap F) (hFm : Measurable F) (hG : Measurable G) :
    IsFiniteMeasureOnCompacts (materialSurfaceVarifold μ F G) := by
  constructor
  intro K hK
  rw [materialSurfaceVarifold, Measure.map_apply (hFm.prodMk hG) hK.measurableSet]
  refine lt_of_le_of_lt (measure_mono ?_) ((hF.isCompact_preimage (hK.image continuous_fst)).measure_lt_top)
  intro x hx
  exact ⟨(F x, G x), hx, rfl⟩

/-- The compact plane factor makes the spatial mass finite on each compact
set whenever the varifold is finite on compact sets. -/
public theorem isFiniteMeasureOnCompacts_surfaceVarifoldMass [BorelSpace E]
    (V : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts V] :
    IsFiniteMeasureOnCompacts (surfaceVarifoldMass V) := by
  constructor
  intro K hK
  rw [surfaceVarifoldMass, Measure.map_apply measurable_fst hK.measurableSet]
  exact (isProperMap_fst_of_compactSpace.isCompact_preimage hK).measure_lt_top

/-- The material pushforward of a proper immersion is a Radon measure
in the finite-dimensional position and Grassmannian topology. -/
public theorem regular_materialSurfaceVarifold
    [TopologicalSpace M] [BorelSpace E]
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] {F : M → E} {G : M → SurfacePlane E}
    (hF : IsProperMap F) (hFm : Measurable F) (hG : Measurable G) :
    Measure.Regular (materialSurfaceVarifold μ F G) := by
  let := isFiniteMeasureOnCompacts_materialSurfaceVarifold μ hF hFm hG
  infer_instance

end LeanGeometry.Ilmanen1995
