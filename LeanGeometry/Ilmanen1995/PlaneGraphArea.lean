module

public import LeanGeometry.Ilmanen1995.PlaneGraphHessian
public import LeanGeometry.Ilmanen1995.ProjectedGraphArea
public import LeanGeometry.Ilmanen1995.PrescribedMode
import all LeanGeometry.Ilmanen1995.FrameGraphNormalCurvature
import LeanGeometry.Ilmanen1995.ImmersedChartAreaFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Projected area and directional defects in arbitrary codimension

No extension of a local graph outside the coordinate patch is needed.
The normal position controls the first Taylor remainder in every unit
direction, including the principal normal at the center of the graph.
-/

namespace LeanGeometry.Ilmanen1995.IsPlaneShrinkerGraphOn

open Function MeasureTheory Set Huisken1990
open scoped InnerProductSpace ContDiff ENNReal

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → P)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {e : Fin 2 → E} {F : P → E} {Ω : Set P} {x z : P}

public theorem projectedChart (h : IsPlaneShrinkerGraphOn e F Ω) (ho : IsOpen Ω) :
    IsProjectedSurfaceChart (F '' Ω) univ (planeCoords e) Ω F :=
  ⟨isOpen_univ, ho, (inter_univ _).symm, h.2.2.1, h.2.1.of_le (by norm_num)⟩

/-- Pointwise Taylor defect for a fixed scalar component. -/
public theorem defect_le (h : IsPlaneShrinkerGraphOn e F Ω)
    (ho : IsOpen Ω) (hz : z ∈ Ω) (hx : x ∈ Ω)
    (hs : ‖D F x - planeLift e‖ ≤ quantitativeCGrad) (n : E) (hn : ‖n‖ = 1) :
    PrescribedMode.defect ((innerSL ℝ n) ∘ F) z x ^ 2 ≤
      4 * ‖chartNormalPosition F frame (F z) x‖ ^ 2 := by
  let T := Submodule.span ℝ (range fun i ↦ D F x (frame i))
  let w := D F x (x - z) - (F x - F z)
  have hw : planeCoords e w = 0 := by
    simp only [w, map_sub, h.planeCoords_fderiv ho hx, h.2.2.1 _ hx, h.2.2.1 _ hz, sub_self]
  have hm : D F x (x-z) ∈ T := by
    unfold T
    rw [span_plane_image]
    exact ⟨_, rfl⟩
  have he : Tᗮ.starProjection w = - chartNormalPosition F frame (F z) x := by
    rw [show w = D F x (x-z) - (F x - F z) from rfl, map_sub,
      Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hm,
      sub_self, zero_sub]
    rfl
  have hb : ‖w‖ ≤ 3 / 2 * ‖Tᗮ.starProjection w‖ := h.vertical_le_normal ho hx hs hw
  rw [he, norm_neg] at hb
  have hd : PrescribedMode.defect ((innerSL ℝ n) ∘ F) z x = ⟪n, w⟫_ℝ := by
    have hf := ((h.2.1.contDiffAt (ho.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    rw [PrescribedMode.defect, ((innerSL ℝ n).hasFDerivAt.comp x hf).fderiv]
    change innerSL ℝ n _ - (innerSL ℝ n _ - innerSL ℝ n _) = innerSL ℝ n w
    simp only [w, map_sub]
    rfl
  rw [hd, ← sq_abs]
  have hn' := abs_real_inner_le_norm n w
  rw [hn, one_mul] at hn'
  have hle : |⟪n, w⟫_ℝ| ≤ 2 * ‖chartNormalPosition F frame (F z) x‖ := by
    linarith [norm_nonneg (chartNormalPosition F frame (F z) x)]
  exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans_eq (by ring)

variable [MeasurableSpace E] [BorelSpace E]

/-- Projection carries the area of any measurable subpatch to the Gram
area in coordinates. The carrier only has to be injective on the chart. -/
public theorem map_restrict_graph_area (h : IsPlaneShrinkerGraphOn e F Ω) (ho : IsOpen Ω)
    {s : Set P} (hs : s ⊆ Ω) (hm : MeasurableSet s) :
    ((μHE[2] : Measure E).restrict (F '' s)).map (planeCoords e) =
      (volume.withDensity (coareaAreaDensity F Ω)).restrict s := by
  have hreg := (h.projectedChart ho).regular
  have hp := (planeCoords e).continuous.measurable
  ext t ht
  have he : (planeCoords e) ⁻¹' t ∩ F '' s = F '' (t ∩ s) := by
    ext y
    constructor
    · rintro ⟨hyt, x, hx, rfl⟩
      exact ⟨x, ⟨(h.2.2.1 x (hs hx)) ▸ (show planeCoords e (F x) ∈ t from hyt), hx⟩, rfl⟩
    · rintro ⟨x, ⟨htx, hx⟩, rfl⟩
      exact ⟨show planeCoords e (F x) ∈ t by rw [h.2.2.1 x (hs hx)]; exact htx, x, hx, rfl⟩
  rw [Measure.map_apply hp ht, Measure.restrict_apply (hp ht), Measure.restrict_apply ht, he]
  exact euclideanHausdorffMeasure_image_eq_gramArea ho (h.2.1.of_le (by norm_num))
    (fun y hy ↦ (hreg.2.2 y hy).2.2.2) hreg.2.1 (inter_subset_right.trans hs) (ht.inter hm)

end LeanGeometry.Ilmanen1995.IsPlaneShrinkerGraphOn
