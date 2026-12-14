module

public import LeanGeometry.Ilmanen1995.SurfaceVarifold
public import LeanGeometry.Ilmanen1995.MaterialNormalField
public import LeanGeometry.Ilmanen1995.MaterialKernelCompactMass
import Mathlib.Tactic.NormNum

/-! # The canonical tangent plane of a material immersion

Countable or uncountable compatible charts determine the same continuous
unoriented tangent plane. The spatial area used in the associated varifold
is the given countably additive material Gram area, including repeated sheets.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function InnerProductSpace MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Pointwise Topology

open Huisken1990 (dualTangent contDiffAt_dualTangent)

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)
local notation "chartVectors" => fun (g : Plane → _) z i ↦ fderiv ℝ g z (frame i)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Tangent plane represented by the orthogonal projection onto the
differential's image. Independence is the material immersion condition. -/
@[expose] public noncomputable def chartSurfacePlane (F : Plane → E) (z : Plane)
    (hImm : LinearIndependent ℝ (chartVectors F z)) : SurfacePlane E :=
  SurfacePlane.ofSubmodule (Submodule.span ℝ (range (chartVectors F z)))
    (by simpa only [Fintype.card_fin] using finrank_span_eq_card hImm)

private theorem starProjection_eq_dualFrame {v : Fin 2 → E} (hv : LinearIndependent ℝ v) :
    (Submodule.span ℝ (range v)).starProjection = ∑ i, rankOne ℝ (dualTangent v i) (v i) := by
  ext z
  let L := Submodule.span ℝ (range v)
  let w := ∑ i, ⟪v i, z⟫_ℝ • dualTangent v i
  have hmem : w ∈ L := by
    apply L.sum_mem
    intro i _
    apply L.smul_mem
    unfold dualTangent
    exact L.sum_mem fun j _ ↦ L.smul_mem _ (Submodule.subset_span (mem_range_self j))
  have hdual (i j : Fin 2) : ⟪dualTangent v i, v j⟫_ℝ = if i = j then 1 else 0 := by
    have hdet := (Matrix.posDef_gram_of_linearIndependent hv).det_pos
    have h := congrFun (congrFun ((Matrix.gram ℝ v).nonsing_inv_mul
      (isUnit_iff_ne_zero.mpr hdet.ne')) i) j
    simpa only [dualTangent, sum_inner, real_inner_smul_left, Matrix.mul_apply,
      Matrix.gram_apply, Matrix.one_apply] using h
  have hperp : z - w ∈ Lᗮ := by
    rw [Submodule.mem_orthogonal']
    intro q hq
    have hker : range v ⊆ LinearMap.ker (innerSL ℝ (z - w)).toLinearMap := by
      rintro _ ⟨j, rfl⟩
      change ⟪z - w, v j⟫_ℝ = 0
      rw [inner_sub_left]
      simp only [w, sum_inner, real_inner_smul_left, hdual, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact sub_eq_zero.mpr (real_inner_comm (v j) z)
    exact (Submodule.span_le.mpr hker) hq
  simpa only [sum_apply, rankOne_apply, ← show (∑ i, ⟪v i, z⟫_ℝ • dualTangent v i) = w from rfl]
    using L.eq_starProjection_of_mem_orthogonal hmem hperp

private theorem continuousAt_chartProjection {F : Plane → E} {U : Set Plane}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hImm : ∀ z ∈ U, LinearIndependent ℝ (chartVectors F z)) {z : Plane} (hz : z ∈ U) :
    ContinuousAt (fun w ↦ (Submodule.span ℝ (range (chartVectors F w))).starProjection) z := by
  let v := chartVectors F
  have hV (i : Fin 2) : ContDiffAt ℝ 1 (fun w ↦ v w i) z :=
    (((hF z hz).contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const
  have hTerm (i : Fin 2) : ContinuousAt
      (fun w ↦ rankOne ℝ (dualTangent (v w) i) (v w i)) z := by
    have hDual := (contDiffAt_dualTangent hV (hImm z hz) i).continuousAt
    exact ((rankOne ℝ).continuous.continuousAt.comp hDual).clm_apply (hV i).continuousAt
  have hSum : ContinuousAt (fun w ↦ ∑ i, rankOne ℝ (dualTangent (v w) i) (v w i)) z := by
    rw [show (fun w ↦ ∑ i, rankOne ℝ (dualTangent (v w) i) (v w i)) =
      (fun w ↦ rankOne ℝ (dualTangent (v w) 0) (v w 0)) +
        (fun w ↦ rankOne ℝ (dualTangent (v w) 1) (v w 1)) from
      funext fun w ↦ by rw [Fin.sum_univ_two]; rfl]
    exact (hTerm 0).add (hTerm 1)
  apply hSum.congr
  filter_upwards [hU.eventually_mem hz] with w hw
  exact (starProjection_eq_dualFrame (hImm w hw)).symm

omit [FiniteDimensional ℝ E] in
private theorem chartVectors_ambient_smul_sub (F : Plane → E) (z : Plane) (c : ℝ) (y : E) :
    chartVectors (fun w ↦ c • (F w - y)) z = fun i ↦ c • chartVectors F z i := by
  funext i
  change fderiv ℝ (c • (fun w ↦ F w - y)) z (frame i) = c • fderiv ℝ F z (frame i)
  rw [fderiv_const_smul_field]
  change c • fderiv ℝ (fun w ↦ F w - y) z (frame i) = _
  rw [fderiv_sub_const]

omit [FiniteDimensional ℝ E] in
/-- A nonzero ambient homothety preserves the full-rank chart differential. -/
public theorem chartSurfaceImmersion_ambient_smul_sub (F : Plane → E) (z : Plane)
    (c : ℝ) (hc : c ≠ 0) (y : E)
    (hImm : LinearIndependent ℝ (chartVectors F z)) :
    LinearIndependent ℝ (chartVectors (fun w ↦ c • (F w - y)) z) := by
  rw [chartVectors_ambient_smul_sub]
  exact hImm.units_smul (fun _ ↦ Units.mk0 c hc)

/-- A nonzero spatial homothety leaves the direction of the actual
chart differential unchanged. -/
public theorem chartSurfacePlane_ambient_smul_sub (F : Plane → E) (z : Plane)
    (c : ℝ) (hc : c ≠ 0) (y : E)
    (hImm : LinearIndependent ℝ (chartVectors F z)) :
    chartSurfacePlane (fun w ↦ c • (F w - y)) z
      (chartSurfaceImmersion_ambient_smul_sub F z c hc y hImm) = chartSurfacePlane F z hImm := by
  apply Subtype.ext
  change (Submodule.span ℝ (range (chartVectors (fun w ↦ c • (F w - y)) z))).starProjection =
    (Submodule.span ℝ (range (chartVectors F z))).starProjection
  rw [chartVectors_ambient_smul_sub, Set.range_smul]
  exact congrArg (fun U : Submodule ℝ E ↦ U.starProjection)
    (Submodule.span_smul_eq_of_isUnit (range (chartVectors F z)) c (isUnit_iff_ne_zero.mpr hc))

section Charts

variable {M ι : Type*} [TopologicalSpace M]
  (a : ι → OpenPartialHomeomorph M Plane) (p : ι → Plane → M)
  (hCover : ∀ x, ∃ i, x ∈ (a i).source) (F : M → E)
  (hImm : ∀ i z, z ∈ (a i).target → LinearIndependent ℝ (chartVectors (F ∘ p i) z))

/-- Assigned from any material chart containing the point. The overlap
theorem shows that the resulting plane does not depend on this chart choice. -/
@[expose] public noncomputable def materialSurfacePlane (x : M) : SurfacePlane E :=
  chartSurfacePlane (F ∘ p (hCover x).choose) (a (hCover x).choose x)
    (hImm _ _ ((a _).map_source (hCover x).choose_spec))

variable
  (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
  (ha : ∀ i j, ContDiffOn ℝ 1 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source)
  (hF : ∀ i, ContDiffOn ℝ 2 (F ∘ p i) (a i).target)

include hInv ha hF in
/-- The assigned tangent plane equals the differential's plane in every
compatible material chart at the point, even on an overlapping image sheet. -/
public theorem materialSurfacePlane_eq_chart {i : ι} {x : M} (hx : x ∈ (a i).source) :
    materialSurfacePlane a p hCover F hImm x =
      chartSurfacePlane (F ∘ p i) (a i x) (hImm i _ ((a i).map_source hx)) := by
  let j := (hCover x).choose
  have hj : x ∈ (a j).source := (hCover x).choose_spec
  have hz := (a i).map_source hx
  have hFz := ((hF i _ hz).contDiffAt ((a i).open_target.mem_nhds hz)).differentiableAt
    (by norm_num)
  have hs := tangentSpan_eq_of_material_chart_overlap (a j) (a i) (hInv j) (hInv i)
    (ha j i) (ha i j) (F := F) ⟨hj, hx⟩ hFz
  apply Subtype.ext
  change (Submodule.span ℝ (range (chartVectors (F ∘ p j) (a j x)))).starProjection =
    (Submodule.span ℝ (range (chartVectors (F ∘ p i) (a i x)))).starProjection
  exact congrArg (fun L : Submodule ℝ E ↦ L.starProjection) hs

include hInv ha hF in
/-- In the operator-norm Grassmannian topology the material tangent plane
is continuous. The proof uses the inverse Gram matrix in each open chart. -/
public theorem continuous_materialSurfacePlane :
    Continuous (materialSurfacePlane a p hCover F hImm) := by
  have hProj : Continuous (fun x ↦ (materialSurfacePlane a p hCover F hImm x).val) := by
    rw [continuous_iff_continuousAt]
    intro x
    let i := (hCover x).choose
    have hx : x ∈ (a i).source := (hCover x).choose_spec
    have hg := continuousAt_chartProjection (a i).open_target (hF i) (hImm i)
      ((a i).map_source hx)
    have hcoord := ((a i).continuousOn x hx).continuousAt ((a i).open_source.mem_nhds hx)
    apply (hg.comp hcoord).congr
    filter_upwards [(a i).open_source.eventually_mem hx] with y hy
    exact (congrArg Subtype.val
      (materialSurfacePlane_eq_chart a p hCover F hImm hInv ha hF hy)).symm
  exact hProj.subtype_mk _

/-- The canonical material tangent field survives a common spatial
translation and nonzero homothety. -/
public theorem materialSurfacePlane_ambient_smul_sub (c : ℝ) (hc : c ≠ 0) (y : E) :
    materialSurfacePlane a p hCover (fun x ↦ c • (F x - y))
      (fun i z hz ↦ chartSurfaceImmersion_ambient_smul_sub (F ∘ p i) z c hc y (hImm i z hz)) =
      materialSurfacePlane a p hCover F hImm := by
  funext x
  exact chartSurfacePlane_ambient_smul_sub (F ∘ p (hCover x).choose) _ c hc y
    (hImm _ _ ((a _).map_source (hCover x).choose_spec))

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E]

/-- The measure attached to the material immersion and its induced Gram area.
Its plane variable is the actual chart differential, identified independently
of the selected covering chart. -/
@[expose] public noncomputable def immersedMaterialSurfaceVarifold (μ : Measure M) :
    Measure (SurfaceVarifoldPoint E) :=
  materialSurfaceVarifold μ F (materialSurfacePlane a p hCover F hImm)

include hInv ha hF in
/-- The spatial mass of the actual material varifold counts all sheets in
the material position pushforward, including sheets sharing a tangent plane. -/
public theorem surfaceVarifoldMass_immersedMaterialSurfaceVarifold
    (μ : Measure M) (hFm : Measurable F) :
    surfaceVarifoldMass (immersedMaterialSurfaceVarifold a p hCover F hImm μ) = μ.map F :=
  surfaceVarifoldMass_materialSurfaceVarifold μ hFm
    (continuous_materialSurfacePlane a p hCover F hImm hInv ha hF).measurable

include hInv ha hF in
/-- The contribution of a material chart is the pushforward of its
Gram area, tagged by position and the canonical tangent projection.
This equality counts each material point belonging to the chart. -/
public theorem immersedMaterialSurfaceVarifold_chart_contribution
    (μ : Measure M) (hFm : Measurable F) (i : ι) (hpi : Measurable (p i))
    (hμ : μ.restrict (a i).source =
      (volume.withDensity (coareaAreaDensity (F ∘ p i) (a i).target)).map (p i)) :
    immersedMaterialSurfaceVarifold a p hCover F hImm (μ.restrict (a i).source) =
      (volume.withDensity (coareaAreaDensity (F ∘ p i) (a i).target)).map
        (fun z ↦ (F (p i z), materialSurfacePlane a p hCover F hImm (p i z))) := by
  have hG := (continuous_materialSurfacePlane a p hCover F hImm hInv ha hF).measurable
  rw [immersedMaterialSurfaceVarifold, materialSurfaceVarifold, hμ,
    Measure.map_map (hFm.prodMk hG) hpi]
  rfl

end Charts

/-- A proper immersion in a compatible countable material atlas gives
an actual Radon varifold. Its area is constructed from the chart Gram
densities, and its mass is their spatial pushforward. -/
public theorem exists_immersedMaterialSurfaceVarifold
    {M : Type*} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
    (a : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M)
    (hCover : ∀ x, ∃ i, x ∈ (a i).source) (F : M → E)
    (hImm : ∀ i z, z ∈ (a i).target → LinearIndependent ℝ (chartVectors (F ∘ p i) z))
    (hp : ∀ i, Measurable (p i)) (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (ha : ∀ i j, ContDiffOn ℝ 1 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source)
    (hF : ∀ i, ContDiffOn ℝ 2 (F ∘ p i) (a i).target) (hProper : IsProperMap F) :
    ∃ μ : Measure M, IsFiniteMeasureOnCompacts μ ∧
      (∀ i, μ.restrict (a i).source =
        (volume.withDensity (coareaAreaDensity (F ∘ p i) (a i).target)).map (p i)) ∧
      Measure.Regular (immersedMaterialSurfaceVarifold a p hCover F hImm μ) ∧
      surfaceVarifoldMass (immersedMaterialSurfaceVarifold a p hCover F hImm μ) = μ.map F := by
  have hUnion : (⋃ i, (a i).source) = univ :=
    eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr (hCover x)
  let flow : ℝ × M → E := F ∘ Prod.snd
  have hFlow (i : ℕ) : ContDiffOn ℝ 1
      (fun z : ℝ × Plane ↦ flow (z.1,p i z.2)) (univ ×ˢ (a i).target) :=
    ((hF i).of_le (by norm_num)).comp contDiff_snd.contDiffOn (fun _ hz ↦ hz.2)
  obtain ⟨μ, _, hμ, hBound⟩ :=
    exists_material_gramArea_kernel_restrict_compactMass isOpen_univ a hUnion ha p hp hInv flow hFlow
  let : IsFiniteMeasureOnCompacts (μ 0) :=
    isFiniteMeasureOnCompacts_of_uniform_material_mass hBound (mem_univ 0)
  have hFm := hProper.continuous.measurable
  have hG := (continuous_materialSurfacePlane a p hCover F hImm hInv ha hF).measurable
  refine ⟨μ 0, inferInstance, ?_, regular_materialSurfaceVarifold (μ 0) hProper hFm hG,
    surfaceVarifoldMass_materialSurfaceVarifold (μ 0) hFm hG⟩
  exact hμ 0 (mem_univ 0)

end LeanGeometry.Ilmanen1995
