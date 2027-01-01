module

public import LeanGeometry.Ilmanen1995.GraphNormalDefect
import all LeanGeometry.Ilmanen1995.GraphNormalDefect
public import LeanGeometry.Ilmanen1995.SheetRadialExcess
public import LeanGeometry.Ilmanen1995.QuantitativeComponentGraphs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From radial excess of a marked component to the graph defect -/

namespace LeanGeometry.Ilmanen1995

open LeanGeometry.Huisken1990 Filter MeasureTheory Set Metric
open scoped InnerProductSpace ContDiff

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : E} {s L R η : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}
    {U : Set Plane} {u : Plane → ℝ} {z : Plane}

private theorem ae_tangent_of_submeasure
    (hg : HasSurfaceTangentGraph W A θ τ)
    {Z : Measure (SurfaceVarifoldPoint E)} (hZ : Z ≤ W) :
    ∀ᵐ q ∂Z, HasStrongSurfaceTangent (surfaceVarifoldMass W).support q.1 q.2 := by
  obtain ⟨_, hA, _, ht, _, _, _, _, _, _, _, htan, _, _, he⟩ := hg
  apply Eventually.filter_mono (ae_mono hZ)
  let : StandardBorelSpace A := hA.standardBorel
  have hf : Measurable (fun y : A ↦ (y.val, τ y)) := measurable_subtype_coe.prodMk ht
  have hi : Function.Injective (fun y : A ↦ (y.val, τ y)) :=
    fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)
  have ha : ∀ᵐ q ∂W, ∃ y : A, q = (y.val, τ y) := by
    rw [he, (hf.measurableEmbedding hi).ae_map_iff]
    exact Eventually.of_forall fun y ↦ ⟨y, rfl⟩
  filter_upwards [ha] with q hq
  obtain ⟨y,rfl⟩ := hq
  exact ((htan y).1 _).mpr rfl

/-- The actual mark on a graph patch agrees almost everywhere with the
tangent computed from the graph. Containment of the graph suffices. -/
public theorem IsLocalComponentSum.integral_graphNormal_eq_of_area
    (hc : IsLocalComponentSum W V (ball p s))
    (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m)
    (harea : (surfaceVarifoldMass (V j)).restrict (ball p s) =
      (μHE[2] : Measure E).restrict ((surfaceVarifoldMass (V j)).support ∩ ball p s))
    (e : OrthonormalBasis (Fin 3) ℝ E)
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hi : frameGraphParam e u '' U ⊆ (surfaceVarifoldMass (V j)).support)
    (hB : closedBall z L ⊆ U)
    (hb : frameGraphParam e u '' closedBall z L ⊆ ball p s) :
    (∫ q in frameGraphParam e u '' closedBall z L,
        ‖chartNormalPosition (frameGraphParam e u) frame (frameGraphParam e u z)
          (frameCoord e q)‖^2 ∂μHE[2]) =
      ∫ q in Prod.fst ⁻¹' (frameGraphParam e u '' closedBall z L),
        ‖(q.1 - frameGraphParam e u z) - q.2.val (q.1 - frameGraphParam e u z)‖^2 ∂(V j) := by
  let F := frameGraphParam e u
  let S := F '' closedBall z L
  let N := fun y ↦ ‖chartNormalPosition F frame (F z) y‖^2
  have hF := contDiffOn_frameGraphParam e hu
  have hS : MeasurableSet S :=
    ((isCompact_closedBall z L).image_of_continuousOn (hF.continuousOn.mono hB)).measurableSet
  have hS' : S ⊆ (surfaceVarifoldMass (V j)).support ∩ ball p s :=
    subset_inter ((image_mono hB).trans hi) hb
  have hmap : ((V j).restrict (Prod.fst ⁻¹' S)).map Prod.fst = (μHE[2] : Measure E).restrict S := by
    rw [← Measure.restrict_map measurable_fst hS]
    change (surfaceVarifoldMass (V j)).restrict S = _
    rw [← Measure.restrict_restrict_of_subset hb, harea,
      Measure.restrict_restrict_of_subset hS']
  have hN : ContinuousOn (fun q ↦ N (frameCoord e q)) S := by
    apply ((graph_continuities e hU hu z).2.2.mono hB).comp (frameCoord e).continuous.continuousOn
    rintro _ ⟨x, hx, rfl⟩
    rwa [show frameCoord e (F x) = x from coord_graph e u x]
  have hchart : IsProjectedSurfaceChart (F '' U) univ (frameCoord e) U F :=
    ⟨isOpen_univ, hU, (inter_univ _).symm, fun y _ ↦ coord_graph e u y, hF⟩
  change (∫ q in S, N (frameCoord e q) ∂μHE[2]) = _
  rw [← hmap, integral_map measurable_fst.aemeasurable
    (by rw [hmap]; exact hN.aestronglyMeasurable hS)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurable_fst hS),
    ae_restrict_of_ae (ae_tangent_of_submeasure hg (hc.le j))] with q hq ht
  rcases q with ⟨x, Q⟩
  change x ∈ S at hq
  obtain ⟨y, hy, rfl⟩ := hq
  have ht' := HasStrongSurfaceTangent.mono ht (hi.trans (hc.support_subset j))
  have hQ := (hchart.unique_strong_tangent (hB hy) Q).mp ht'
  change N (frameCoord e (F y)) = ‖(F y - F z) - Q.val (F y - F z)‖^2
  rw [show frameCoord e (F y) = y from coord_graph e u y, hQ]
  unfold N chartNormalPosition
  rw [Submodule.starProjection_orthogonal_val]
  rfl

/-- The actual mark on a graph patch agrees almost everywhere with the
tangent computed from the graph. Containment of the graph suffices. -/
public theorem HasLocalUnitSheets.integral_graphNormal_eq
    (hc : HasLocalUnitSheets W θ p s η V)
    (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m)
    (e : OrthonormalBasis (Fin 3) ℝ E)
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hi : frameGraphParam e u '' U ⊆ (surfaceVarifoldMass (V j)).support)
    (hB : closedBall z L ⊆ U)
    (hb : frameGraphParam e u '' closedBall z L ⊆ ball p s) :
    (∫ q in frameGraphParam e u '' closedBall z L,
        ‖chartNormalPosition (frameGraphParam e u) frame (frameGraphParam e u z)
          (frameCoord e q)‖^2 ∂μHE[2]) =
      ∫ q in Prod.fst ⁻¹' (frameGraphParam e u '' closedBall z L),
        ‖(q.1 - frameGraphParam e u z) - q.2.val (q.1 - frameGraphParam e u z)‖^2 ∂(V j) :=
  hc.2.1.integral_graphNormal_eq_of_area hg j (hc.area hg j) e hU hu hi hB hb

/-- The defect on a prescribed parameter ball is bounded by the area slack
and the shrinker drift at three times its radius. -/
public theorem HasLocalUnitSheets.graphDefect_le
    (hc : HasLocalUnitSheets W θ p s η V)
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hη : 0 < η) (j : Fin m)
    (e : OrthonormalBasis (Fin 3) ℝ E)
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hi : frameGraphParam e u '' U ⊆ (surfaceVarifoldMass (V j)).support)
    (hL : 0 < L) (hB : closedBall z L ⊆ U)
    (hs : ∀ y ∈ closedBall z L, ‖fderiv ℝ u y‖ ≤ quantitativeCGrad)
    (hscale : 3 * L ≤ s)
    (hsub : ball (frameGraphParam e u z) (3 * L) ⊆ ball p s) :
    (∫ x in closedBall z L, (fderiv ℝ u x (x-z) - (u x-u z))^2) ≤
      Real.pi * (324 * (η + 3 * L * (‖frameGraphParam e u z‖ + 3 * L))) * L ^ 4 := by
  let F := frameGraphParam e u
  let S := F '' closedBall z L
  let y := F z
  let G := fun q : SurfaceVarifoldPoint E ↦ ‖(q.1 - y) - q.2.val (q.1 - y)‖ ^ 2
  have hz := mem_closedBall_self (x := z) hL.le
  have hS : S ⊆ ball y (3 * L) := by
    rintro _ ⟨x, hx, rfl⟩
    have h := (convex_closedBall z L).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ (hu.contDiffAt (hU.mem_nhds (hB hw))).differentiableAt_one) hs hz hx
    rw [Real.norm_eq_abs] at h
    rw [mem_ball, dist_eq_norm]
    have hd : ‖x - z‖ ≤ L := by simpa only [mem_closedBall, dist_eq_norm] using hx
    exact (norm_frameGraphParam_sub_le e h).trans_lt (by linarith)
  have hd := integral_graphDefect_sq_le_mul_graphArea_normal_sq e hU hu hB hs
  rw [hc.integral_graphNormal_eq hg j e hU hu hi hB (hS.trans hsub)] at hd
  have hiG : IntegrableOn G (Prod.fst ⁻¹' ball y (3 * L)) (V j) := by
    let := hc.2.1.1 j
    have hC : Continuous G :=
      (continuous_surfaceVarifoldNormalPosition.comp
        ((continuous_fst.sub continuous_const).prodMk continuous_snd)).norm.pow 2
    exact (hC.continuousOn.integrableOn_compact
      (isProperMap_fst_of_compactSpace.isCompact_preimage (isCompact_closedBall _ _))).mono_set
        (preimage_mono ball_subset_closedBall)
  have hE := hc.radialExcess_le hη j (hi (mem_image_of_mem _ (hB hz)))
    ⟨by positivity, hscale⟩ hsub
  have hJ : √(1 + quantitativeCGrad ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num [quantitativeCGrad]
  refine hd.trans ?_
  calc
    _ ≤ 2 * (∫ q in Prod.fst ⁻¹' ball y (3 * L), G q ∂(V j)) :=
      mul_le_mul hJ (setIntegral_mono_set hiG (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (preimage_mono hS))) (integral_nonneg fun _ ↦ sq_nonneg _)
        (by norm_num)
    _ ≤ 2 * (2 * Real.pi * (3 * L)^4 * (η + 3 * L * (‖y‖ + 3 * L))) :=
      mul_le_mul_of_nonneg_left hE (by norm_num)
    _ = _ := by unfold y F; ring

end LeanGeometry.Ilmanen1995
