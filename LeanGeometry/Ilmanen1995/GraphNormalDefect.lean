module

public import LeanGeometry.Ilmanen1995.ShrinkerChartClassical
public import LeanGeometry.Ilmanen1995.ImmersedChartAreaFormula
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Graph defect and normal displacement for Ilmanen (1995), (23)

The parameter plane has the product max norm. The Gram Jacobian is computed
in the coordinate frame, not using an inner product on the parameter space.
-/

namespace LeanGeometry.Ilmanen1995

open LeanGeometry.Huisken1990 MeasureTheory Metric Set
open scoped InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "e₁" => ((1, 0) : Plane)
local notation "e₂" => ((0, 1) : Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (e : OrthonormalBasis (Fin 3) ℝ E) {u : Plane → ℝ} {x : Plane}

private theorem coord_graph (u : Plane → ℝ) (y : Plane) :
    frameCoord e (frameGraphParam e u y) = y := by
  ext <;> simp [frameCoord, frameGraphParam, inner_add_right, real_inner_smul_right,
    orthonormal_iff_ite.mp e.orthonormal]

private theorem graph_tangent (hu : DifferentiableAt ℝ u x) (v : Plane) :
    fderiv ℝ (frameGraphParam e u) x v = v.1 • e 0 + v.2 • e 1 + fderiv ℝ u x v • e 2 := by
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)).smul_const (e 0)
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)).smul_const (e 1)
  exact DFunLike.congr_fun ((h₁.add h₂).add (hu.hasFDerivAt.smul_const (e 2))).fderiv v

/-- The graph area factor in the two coordinate directions. -/
public theorem surfaceDensity_frameGraphParam_eq (hu : DifferentiableAt ℝ u x) :
    surfaceDensity (frameGraphParam e u) frame x =
      √(1 + (fderiv ℝ u x e₁)^2 + (fderiv ℝ u x e₂)^2) := by
  unfold surfaceDensity
  congr 1
  simp only [Matrix.det_fin_two, Matrix.gram_apply, graph_tangent e hu, inner_add_right,
    inner_add_left, real_inner_smul_left, real_inner_smul_right]
  simp [orthonormal_iff_ite.mp e.orthonormal]
  ring

private theorem plane_components (D : Plane →L[ℝ] ℝ) (v : Plane) :
    D v = v.1 * D e₁ + v.2 * D e₂ := by
  calc
    D v = D (v.1 • e₁ + v.2 • e₂) := by congr 1; ext <;> simp
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

/-- Testing the derivative on the two diagonals avoids a dimension loss
when converting the max-norm operator bound to a bound on the area factor. -/
public theorem surfaceDensity_frameGraphParam_le (hu : DifferentiableAt ℝ u x)
    {δ : ℝ} (hs : ‖fderiv ℝ u x‖ ≤ δ) :
    surfaceDensity (frameGraphParam e u) frame x ≤ √(1 + δ^2) := by
  rw [surfaceDensity_frameGraphParam_eq e hu]
  apply Real.sqrt_le_sqrt
  have aux (v : Plane) (hv : ‖v‖ = 1) :
      (v.1 * fderiv ℝ u x e₁ + v.2 * fderiv ℝ u x e₂)^2 ≤ δ^2 := by
    rw [← plane_components]
    have h := (fderiv ℝ u x).le_opNorm v
    rw [hv, mul_one, Real.norm_eq_abs] at h
    exact sq_le_sq.mpr ((h.trans hs).trans (le_abs_self _))
  have hp := aux (1, 1) (by simp [Prod.norm_def])
  have hm := aux (1, -1) (by simp [Prod.norm_def])
  dsimp only at hp hm
  linarith

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
/-- Exact squared graph defect: the projection is onto the orthogonal
complement of the actual graph tangent space at `x`, with center over `z`. -/
public theorem graphDefect_sq_eq_density_sq_mul_normal_sq
    (hu : DifferentiableAt ℝ u x) (z : Plane) :
    (fderiv ℝ u x (x-z) - (u x-u z))^2 =
      surfaceDensity (frameGraphParam e u) frame x ^ 2 *
        ‖chartNormalPosition (frameGraphParam e u) frame (frameGraphParam e u z) x‖^2 := by
  let F := frameGraphParam e u
  let a := fderiv ℝ u x e₁
  let b := fderiv ℝ u x e₂
  let T := Submodule.span ℝ (range fun i ↦ fderiv ℝ F x (frame i))
  let n := (-a) • e 0 + (-b) • e 1 + e 2
  let p := Tᗮ.starProjection (F x - F z)
  have hn : n ∈ Tᗮ := by
    have hker : T ≤ LinearMap.ker (innerSL ℝ n).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change ⟪n, fderiv ℝ F x (frame i)⟫_ℝ = 0
      fin_cases i <;> simp [n, a, b, F, graph_tangent e hu, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
    exact (Submodule.mem_orthogonal' _ _).mpr fun w hw ↦ hker hw
  have hp : p ∈ Tᗮ := Tᗮ.starProjection_apply_mem _
  have ht (i : Fin 2) : ⟪fderiv ℝ F x (frame i), p⟫_ℝ = 0 :=
    hp _ (Submodule.subset_span (mem_range_self i))
  have h₀ : ⟪e 0, p⟫_ℝ = -(a * ⟪e 2, p⟫_ℝ) := by
    apply eq_neg_of_add_eq_zero_left
    simpa [F, a, graph_tangent e hu, inner_add_left, real_inner_smul_left] using ht 0
  have h₁ : ⟪e 1, p⟫_ℝ = -(b * ⟪e 2, p⟫_ℝ) := by
    apply eq_neg_of_add_eq_zero_left
    simpa [F, b, graph_tangent e hu, inner_add_left, real_inner_smul_left] using ht 1
  have hnorm : ‖p‖^2 = ⟪e 0, p⟫_ℝ^2 + ⟪e 1, p⟫_ℝ^2 + ⟪e 2, p⟫_ℝ^2 := by
    have h := congrArg (fun v ↦ ⟪v, p⟫_ℝ) (e.sum_repr' p)
    simpa only [Fin.sum_univ_three, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, sq] using h.symm
  have hnp : ⟪n, F x - F z⟫_ℝ = ⟪n, p⟫_ℝ := by
    apply sub_eq_zero.mp
    rw [← inner_sub_right]
    exact Submodule.sub_starProjection_mem_orthogonal _ n hn
  have hd : fderiv ℝ u x (x-z) - (u x-u z) = -⟪n, p⟫_ℝ := by
    rw [← hnp, plane_components]
    simp [n, a, b, F, frameGraphParam, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
    ring
  rw [hd, surfaceDensity_frameGraphParam_eq e hu, Real.sq_sqrt (by positivity)]
  change (-⟪n, p⟫_ℝ)^2 = (1 + a^2 + b^2) * ‖p‖^2
  simp only [n, hnorm, inner_add_left, real_inner_smul_left, h₀, h₁]
  ring

variable {U : Set Plane} {z : Plane} {L δ : ℝ}

/-- One Jacobian accounts for surface area, the other for the slope loss. -/
public theorem graphDefect_sq_le_mul_surfaceDensity_normal_sq
    (hu : DifferentiableAt ℝ u x) (hs : ‖fderiv ℝ u x‖ ≤ δ) (z : Plane) :
    (fderiv ℝ u x (x-z) - (u x-u z))^2 ≤
      √(1 + δ^2) * (surfaceDensity (frameGraphParam e u) frame x *
        ‖chartNormalPosition (frameGraphParam e u) frame (frameGraphParam e u z) x‖^2) := by
  rw [graphDefect_sq_eq_density_sq_mul_normal_sq e hu z, sq (surfaceDensity _ _ _), mul_assoc]
  exact mul_le_mul_of_nonneg_right (surfaceDensity_frameGraphParam_le e hu hs)
    (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))

private theorem graph_continuities (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (z : Plane) :
    ContinuousOn (fun x ↦ (fderiv ℝ u x (x-z) - (u x-u z))^2) U ∧
    ContinuousOn (surfaceDensity (frameGraphParam e u) frame) U ∧
    ContinuousOn (fun x ↦
      ‖chartNormalPosition (frameGraphParam e u) frame (frameGraphParam e u z) x‖^2) U := by
  have hd := hu.continuousOn_fderiv_of_isOpen hU le_rfl
  have hdiff (y : Plane) (hy : y ∈ U) :=
    (hu.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy)
  have hD : ContinuousOn (fun x ↦ (fderiv ℝ u x (x-z) - (u x-u z))^2) U :=
    ((hd.clm_apply (continuousOn_id.sub continuousOn_const)).sub
      (hu.continuousOn.sub continuousOn_const)).pow 2
  have hJ : ContinuousOn (surfaceDensity (frameGraphParam e u) frame) U := by
    have hv (v : Plane) : ContinuousOn (fun y ↦ (fderiv ℝ u y v)^2) U :=
      (hd.clm_apply continuousOn_const).pow 2
    exact (((continuousOn_const.add (hv e₁)).add (hv e₂)).sqrt).congr
      (fun y hy ↦ surfaceDensity_frameGraphParam_eq e (hdiff y hy))
  have hj (y : Plane) (hy : y ∈ U) : surfaceDensity (frameGraphParam e u) frame y ^ 2 ≠ 0 := by
    rw [surfaceDensity_frameGraphParam_eq e (hdiff y hy)]
    positivity
  refine ⟨hD, hJ, (hD.div (hJ.pow 2) hj).congr ?_⟩
  intro y hy
  simp only [Pi.div_apply, Pi.pow_apply]
  rw [eq_div_iff (hj y hy), mul_comm]
  exact (graphDefect_sq_eq_density_sq_mul_normal_sq e (hdiff y hy) z).symm

/-- Defect on the max-norm closed ball controlled by the normal displacement
integrated against the graph area element in base coordinates. -/
public theorem integral_graphDefect_sq_le_mul_integral_density_normal_sq
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (hB : closedBall z L ⊆ U)
    (hs : ∀ x ∈ closedBall z L, ‖fderiv ℝ u x‖ ≤ δ) :
    (∫ x in closedBall z L, (fderiv ℝ u x (x-z) - (u x-u z))^2) ≤
      √(1 + δ^2) * ∫ x in closedBall z L, surfaceDensity (frameGraphParam e u) frame x *
        ‖chartNormalPosition (frameGraphParam e u) frame (frameGraphParam e u z) x‖^2 := by
  obtain ⟨hD, hJ, hN⟩ := graph_continuities e hU hu z
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((hD.mono hB).integrableOn_compact (isCompact_closedBall z L))
    ((continuousOn_const.mul ((hJ.mul hN).mono hB)).integrableOn_compact
      (isCompact_closedBall z L)) measurableSet_closedBall ?_
  intro y hy
  exact graphDefect_sq_le_mul_surfaceDensity_normal_sq e
    ((hu.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hB hy))) (hs y hy) z

variable [MeasurableSpace E] [BorelSpace E]

/-- Projecting the actual graph area to the base gives the Gram-weighted
measure. No measurability or regularity of `u` off the chart is needed. -/
public theorem map_frameCoord_restrict_frameGraphParam_area
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) {s : Set Plane} (hs : s ⊆ U)
    (hm : MeasurableSet s) :
    ((μHE[2] : Measure E).restrict (frameGraphParam e u '' s)).map (frameCoord e) =
      (volume.withDensity (coareaAreaDensity (frameGraphParam e u) U)).restrict s := by
  let F := frameGraphParam e u
  have hI : Function.Injective F := Function.LeftInverse.injective (coord_graph e u)
  have hR (y : Plane) (hy : y ∈ U) : LinearIndependent ℝ (fun i ↦ fderiv ℝ F y (frame i)) := by
    have hd := (hu.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy)
    have h (v : Plane) : frameCoord e (fderiv ℝ F y v) = v := by
      ext <;> simp [F, graph_tangent e hd, frameCoord, inner_add_right, real_inner_smul_right,
        orthonormal_iff_ite.mp e.orthonormal]
    apply linearIndependent_fin2.mpr
    constructor
    · intro he
      have hh := congrArg (frameCoord e) he
      simp [h] at hh
    · intro a he
      have hh := congrArg (frameCoord e) he
      simp [h] at hh
  have hp := (frameCoord e).continuous.measurable
  ext t ht
  have he : (frameCoord e) ⁻¹' t ∩ F '' s = F '' (t ∩ s) := by
    rw [← image_preimage_inter]
    rw [preimage_preimage, show (fun y ↦ frameCoord e (F y)) = id from funext (coord_graph e u),
      preimage_id]
  rw [Measure.map_apply hp ht, Measure.restrict_apply (hp ht), Measure.restrict_apply ht, he]
  exact euclideanHausdorffMeasure_image_eq_gramArea hU (contDiffOn_frameGraphParam e hu)
    hR hI.injOn (inter_subset_right.trans hs) (ht.inter hm)

/-- Area formula for a continuous function of the base coordinates on a graph patch. -/
public theorem integral_frameCoord_frameGraphParam_area
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) {s : Set Plane} (hs : s ⊆ U)
    (hm : MeasurableSet s) {g : Plane → ℝ} (hg : ContinuousOn g s) :
    (∫ p in frameGraphParam e u '' s, g (frameCoord e p) ∂μHE[2]) =
      ∫ x in s, surfaceDensity (frameGraphParam e u) frame x * g x := by
  have hmap := map_frameCoord_restrict_frameGraphParam_area e hU hu hs hm
  have htop : ∀ᵐ x ∂volume.restrict s, coareaAreaDensity (frameGraphParam e u) U x < ⊤ := by
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [coareaAreaDensity, indicator_of_mem (hs hx)]
    exact ENNReal.ofReal_lt_top
  rw [← integral_map (φ := frameCoord e) (f := g)
    (frameCoord e).continuous.measurable.aemeasurable (by rw [hmap]; exact hg.aestronglyMeasurable hm),
    hmap, setIntegral_withDensity_eq_setIntegral_toReal_smul
      (measurable_coareaAreaDensity hU (contDiffOn_frameGraphParam e hu)) htop g hm]
  apply setIntegral_congr_fun hm
  intro y hy
  simp only [coareaAreaDensity, indicator_of_mem (hs hy), surfaceDensity,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul]

/-- Graph comparison for (23), centered over `z`, with normalized Hausdorff
area on the image of the parameter ball, not an ambient ball. -/
public theorem integral_graphDefect_sq_le_mul_graphArea_normal_sq
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (hB : closedBall z L ⊆ U)
    (hs : ∀ x ∈ closedBall z L, ‖fderiv ℝ u x‖ ≤ δ) :
    (∫ x in closedBall z L, (fderiv ℝ u x (x-z) - (u x-u z))^2) ≤
      √(1 + δ^2) * ∫ p in frameGraphParam e u '' closedBall z L,
        ‖chartNormalPosition (frameGraphParam e u) frame (frameGraphParam e u z)
          (frameCoord e p)‖^2 ∂μHE[2] := by
  have hN := (graph_continuities e hU hu z).2.2.mono hB
  rw [integral_frameCoord_frameGraphParam_area e hU hu hB measurableSet_closedBall hN]
  exact integral_graphDefect_sq_le_mul_integral_density_normal_sq e hU hu hB hs

end LeanGeometry.Ilmanen1995
