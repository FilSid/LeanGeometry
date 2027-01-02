module

public import LeanGeometry.Ilmanen1995.PlaneGraphPolar
public import LeanGeometry.Ilmanen1995.ExtendedPrincipalPlaneGraph
public import LeanGeometry.Ilmanen1995.PlaneSheetDefect
public import LeanGeometry.Ilmanen1995.SheetNormalCurvature
public import LeanGeometry.Ilmanen1995.SheetRadialExcess
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Point selection and the actual sheet in arbitrary codimension

The selected scale is at most 1/512 of the radius. The small variation
of slope on that scale places the closed parameter square in a ball of
radius 7/4 times the scale.
-/

namespace LeanGeometry.Ilmanen1995
open MeasureTheory Set Metric Filter Real
open scoped InnerProductSpace
local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem small_image {e : Fin 2 → E} {F : P → E} {z : P} {k L : ℝ}
    (hL : 0 < L) (hk : 0 < k) (hcap : L*k ≤ 1/256)
    (hF : IsPlaneShrinkerGraphOn e F (ball z (3*L))) (hz : D F z = planeLift e)
    (hH : ∀ x ∈ ball z (3*L), ‖D (D F) x‖ ≤ 8*k) :
    F '' closedBall z L ⊆ ball (F z) (7*L/4) := by
  have ho : closedBall z L ⊆ ball z (3*L) := closedBall_subset_ball (by linarith)
  have hc (y) (hy : y ∈ closedBall z L) := hF.2.1.contDiffAt (isOpen_ball.mem_nhds (ho hy))
  have h₀ : z ∈ closedBall z L := mem_closedBall_self hL.le
  have hd (x) (hx : x ∈ closedBall z L) : ‖x-z‖ ≤ L := by
    rwa [← dist_eq_norm, ← mem_closedBall]
  have hg (y) (hy : y ∈ closedBall z L) : ‖D F y‖ ≤ 13/8 := by
    have h := (convex_closedBall z L).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ ((hc w hw).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (fun _ hw ↦ hH _ (ho hw)) h₀ hy
    have hl : ‖planeLift e‖ ≤ 3/2 :=
      (planeLift e).opNorm_le_bound (by norm_num) (norm_planeLift_le_three_halves hF.1)
    rw [hz] at h
    linarith only [h.trans (mul_le_mul_of_nonneg_left (hd y hy) (by positivity)),
      norm_sub_norm_le (D F y) (planeLift e), hl, hcap]
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_ball, dist_eq_norm]
  have hm := (convex_closedBall z L).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy ↦ (hc _ hy).differentiableAt (by norm_num)) hg h₀ hx
  linarith only [hm,hd x hx,hL]

variable [MeasurableSpace E] [BorelSpace E] {p a : E} {s η ε δ α t : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}

/-- A radial moment bound for each selected center and scale implies
the intrinsic curvature bound on the quarter ball. -/
public theorem HasLocalUnitSheets.plane_selection_of_radial_moment
    (hc : HasLocalUnitSheets W θ p s η V) (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m)
    (ht : 0 < t) (hts : t ≤ s) (ha : closedBall a (t/2) ⊆ ball p s)
    (hsmall : s * (‖p‖ + s) ≤ ε) (hε : ε ≤ 1/1024)
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/512)
    (herr : ε ^ 2 + 2048 * α ≤ δ ^ 2)
    (hmoment : ∀ q ∈ (surfaceVarifoldMass (V j)).support ∩ closedBall a (t/2),
      ∀ L : ℝ, 0 < L → 256*L ≤ t/2 - dist q a →
      4 * (∫ b in Prod.fst ⁻¹' ball q (7*L/4), ‖(b.1 - q) - b.2.val (b.1 - q)‖ ^ 2 ∂(V j))
        ≤ π * α * L ^ 4) :
    ∀ x ∈ (surfaceVarifoldMass (V j)).support ∩ ball a (t/4),
      t * supportMaxNormalCurvature (surfaceVarifoldMass (V j)).support x ≤ 2048 * δ := by
  let S := (surfaceVarifoldMass (V j)).support
  let k := supportMaxNormalCurvature S
  let K := S ∩ closedBall a (t/2)
  have hK : IsCompact K := (isCompact_closedBall a (t/2)).inter_left Measure.isClosed_support
  have hk : ContinuousOn k K := (hc.continuousOn_supportMaxNormalCurvature hg j).mono
    (inter_subset_inter_right _ ha)
  have hs := hc.1
  have htR : t ≤ ‖p‖ + s := hts.trans (le_add_of_nonneg_left (norm_nonneg p))
  have hts' := (mul_le_mul_of_nonneg_right hts (by positivity : 0 ≤ ‖p‖ + s)).trans hsmall
  intro x hx
  refine PrescribedMode.selected_plane_curvature_le hK hk ht htR hts' hε hα hδ hδ' herr ?_ x
    ⟨⟨hx.1, mem_closedBall.mpr (by linarith [mem_ball.mp hx.2])⟩, hx.2⟩
  intro q hq L hL hsize hkq hcap hloc
  have hball : ball q (8*L) ⊆ closedBall a (t/2) := by
    intro w hw
    exact mem_closedBall.mpr (by linarith [dist_triangle w q a, mem_ball.mp hw])
  have hinner := hball.trans ha
  have hq' := ha hq.2
  have hqbound : ‖q‖ ≤ ‖p‖ + s := by
    linarith [norm_sub_norm_le q p, dist_eq_norm q p, mem_ball.mp hq']
  obtain ⟨e,F,hp,hd,hF,hi,he,hgrad⟩ := (hc.smooth_graph hg j ⟨hq.1,hq'⟩
    ).exists_extended_principal_plane_graph hL hkq hcap
      (fun _ hw ↦ hc.smooth_graph hg j ⟨hw.1,hinner hw.2⟩)
      (fun _ hw ↦ hloc _ ⟨⟨hw.1,hball hw.2⟩,hw.2⟩)
  let z := planeCoords e q
  have hB : closedBall z L ⊆ ball z (3*L) := closedBall_subset_ball (by linarith)
  have hH (y) (hy : y ∈ ball z (3*L)) := (hgrad y hy).2.2
  refine ⟨e,F,hp,hqbound,hF.mono (ball_subset_ball (by linarith)),hd,he,
    fun y hy ↦ hH y (hB (ball_subset_closedBall hy)),?_⟩
  intro n hn
  have hS : F '' closedBall z L ⊆ ball q (7*L/4) := by
    have h := small_image hL hkq hcap hF hd hH
    rwa [show F z = q from hp] at h
  have hU := hS.trans ((ball_subset_ball (by linarith : 7*L/4 ≤ 8*L)).trans hinner)
  have hd' := hc.plane_defect_le hg j isOpen_ball hF hi hB hU (fun y hy ↦ (hgrad y (hB hy)).1) n hn
  rw [show F z = q from hp] at hd'
  let G := fun b : SurfaceVarifoldPoint E ↦ ‖(b.1 - q) - b.2.val (b.1 - q)‖ ^ 2
  have hiG : IntegrableOn G (Prod.fst ⁻¹' ball q (7*L/4)) (V j) := by
    let := hc.2.1.1 j
    have hC : Continuous G :=
      (continuous_surfaceVarifoldNormalPosition.comp
        ((continuous_fst.sub continuous_const).prodMk continuous_snd)).norm.pow 2
    exact (hC.continuousOn.integrableOn_compact
      (isProperMap_fst_of_compactSpace.isCompact_preimage (isCompact_closedBall _ _))).mono_set
        (preimage_mono ball_subset_closedBall)
  exact hd'.trans ((mul_le_mul_of_nonneg_left (setIntegral_mono_set hiG
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall (preimage_mono hS)))
    (by norm_num : (0:ℝ) ≤ 4)).trans (hmoment q hq L hL hsize))

end LeanGeometry.Ilmanen1995
