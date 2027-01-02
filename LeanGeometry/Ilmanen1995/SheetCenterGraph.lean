module

public import LeanGeometry.Ilmanen1995.SheetPrescribedCurvature
public import LeanGeometry.Ilmanen1995.SheetGraphExhaustion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # A graph through each interior sheet point at a prescribed scale -/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set Metric

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p q : E} {s η ε δ : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}

private theorem prescribed_patch
    (hc : HasLocalUnitSheets W θ p s η V) (hg : HasSurfaceTangentGraph W A θ τ)
    (j : Fin m) (hdim : Module.finrank ℝ E = 3) (hδ : δ ≤ 1/512)
    (hcurv : ∀ x ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/4),
      s * supportMaxNormalCurvature (surfaceVarifoldMass (V j)).support x ≤ 2048 * δ)
    (hq : q ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/6)) :
    ∃ (e : OrthonormalBasis (Fin 3) ℝ E) (u : P → ℝ),
      let z := frameCoord e q
      let Ω := ball z (3 * (s / 1024))
      frameGraphParam e u z = q ∧ D u z = 0 ∧ IsClassicalShrinkerGraphOn u Ω ∧
      frameGraphParam e u '' Ω ⊆ (surfaceVarifoldMass (V j)).support ∧
      (∀ y ∈ Ω, ‖D u y‖ ≤ quantitativeCGrad) ∧
      ∀ y ∈ Ω, s * ‖D (D u) y‖ ≤ 8192 * δ := by
  let L := s / 1024
  let k := 4 / s
  let S := (surfaceVarifoldMass (V j)).support
  have hs := hc.1
  have hL : 0 < L := by unfold L; positivity
  have hk : 0 < k := by unfold k; positivity
  have hcap : L * k ≤ 1 / 256 := by unfold L k; field_simp; norm_num
  have hsub : ball q (8 * L) ⊆ ball p (s/4) := by
    intro x hx
    rw [mem_ball]
    unfold L at hx
    linarith [mem_ball.mp hx, mem_ball.mp hq.2, dist_triangle x q p]
  have hsub' := hsub.trans (ball_subset_ball (by linarith : s/4 ≤ s))
  obtain ⟨e, r, g, hr, hp, hz, hg', hi⟩ := hc.exists_horizontal_graph hg j hdim
    ⟨hq.1, ball_subset_ball (by linarith : s/6 ≤ s) hq.2⟩
  have hbound (u : P → ℝ) (Ω : Set P) (ho : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
      (hi : frameGraphParam e u '' Ω ⊆ S) (y : P) (hy : y ∈ Ω)
      (hd : dist (frameGraphParam e u y) q < 8 * L) :
      s * chartMaxNormalCurvature (frameGraphParam e u) y ≤ 2048 * δ := by
    rw [hc.frameGraphParam_curvature hg j e ho hu hi hy (hsub' (mem_ball.mpr hd))]
    exact hcurv _ ⟨hi (mem_image_of_mem _ hy), hsub (mem_ball.mpr hd)⟩
  have hrough (u : P → ℝ) (Ω : Set P) (ho : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
      (hi : frameGraphParam e u '' Ω ⊆ S) (y : P) (hy : y ∈ Ω)
      (hd : dist (frameGraphParam e u y) q < 8 * L) :
      chartMaxNormalCurvature (frameGraphParam e u) y ≤ 2*k := by
    apply le_of_mul_le_mul_left _ hs
    have he : s * (2 * k) = 8 := by unfold k; field_simp; ring
    linarith [hbound u Ω ho hu hi y hy hd]
  obtain ⟨u, hu, h0, hclass, him⟩ := exists_extended_shrinker_graph e (Z := V j)
    (U₀ := ball p s) hL hk hcap hr hp hz hg' hi
    (fun _ hx ↦ hc.smooth_graph hg j ⟨hx.1, hsub' hx.2⟩) hrough
  have hfull := graph_bounds_3L e hL hk hcap le_rfl hclass.1 h0 (by
    rw [hu]; exact hrough u _ isOpen_ball hclass.1 him)
  refine ⟨e, u, hu, h0, hclass, him, fun y hy ↦ (hfull y hy).1, ?_⟩
  intro y hy
  obtain ⟨hslope, hdist⟩ := hfull y hy
  rw [hu] at hdist
  have hh := norm_fderiv_fderiv_le_four_mul_chartMaxNormalCurvature e
    (hclass.1.contDiffAt (isOpen_ball.mem_nhds hy)) hslope
  linarith only [mul_le_mul_of_nonneg_left hh hs.le,
    hbound u _ isOpen_ball hclass.1 him y hy (by linarith)]

/-- For every interior point of a sheet, a graph in a tangent frame has
prescribed radius, controls both derivatives, and captures the full support
of that sheet in the smaller ambient ball. Other sheets may cross it. -/
public theorem HasLocalUnitSheets.prescribed_center_graph
    (hc : HasLocalUnitSheets W θ p s η V) (hg : HasSurfaceTangentGraph W A θ τ)
    (hη : 0 < η) (j : Fin m) (hdim : Module.finrank ℝ E = 3)
    (hsmall : s * (‖p‖ + s) ≤ ε) (hε : ε ≤ 1/1024)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/512)
    (herr : ε ^ 2 + 2048 * (324 * (η + ε / 128)) ≤ δ ^ 2)
    (hq : q ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/8)) :
    ∃ (e : OrthonormalBasis (Fin 3) ℝ E) (u : P → ℝ),
      let z := frameCoord e q
      let Ω := ball z (3 * (s / 1024))
      frameGraphParam e u z = q ∧ D u z = 0 ∧ IsClassicalShrinkerGraphOn u Ω ∧
      frameGraphParam e u '' Ω ⊆ (surfaceVarifoldMass (V j)).support ∧
      (∀ y ∈ Ω, ‖D u y‖ ≤ quantitativeCGrad) ∧
      (∀ y ∈ Ω, s * ‖D (D u) y‖ ≤ 8192 * δ) ∧
      (surfaceVarifoldMass (V j)).support ∩ ball q (s / 102400) ⊆ frameGraphParam e u '' Ω := by
  have hs := hc.1
  have hε₀ := (show 0 ≤ s * (‖p‖ + s) by positivity).trans hsmall
  have hη' : η ≤ 1 / 20 := by
    linarith [sq_nonneg ε, pow_le_pow_left₀ hδ hδ' 2]
  have hcurv := hc.intrinsic_curvature_le hg hη j hdim hsmall hε hδ hδ' herr
  obtain ⟨e, u, hu, h0, hclass, him, hslope, hH⟩ := prescribed_patch hc hg j hdim hδ' hcurv
    ⟨hq.1, ball_subset_ball (by linarith : s/8 ≤ s/6) hq.2⟩
  refine ⟨e, u, hu, h0, hclass, him, hslope, hH, ?_⟩
  rw [show s / 102400 = s / 1024 / 100 by ring]
  refine hc.support_subset_graph hg j hη' ⟨by positivity, by linarith⟩ ?_ e hu
    (hclass.1.of_le (by norm_num)) him hslope ?_
  · intro x hx
    rw [mem_ball]
    linarith [dist_triangle x q p, mem_ball.mp hx, mem_ball.mp hq.2]
  · intro x hx
    have hx' : x ∈ ball p (s/6) := mem_ball.mpr (by
      linarith [dist_triangle x q p, mem_ball.mp hx.2, mem_ball.mp hq.2])
    obtain ⟨f, g, he, _, hc', hi, hsl, _⟩ :=
      prescribed_patch hc hg j hdim hδ' hcurv ⟨hx.1, hx'⟩
    exact ⟨f, g, he, hc'.1.of_le (by norm_num), hi, hsl⟩

end LeanGeometry.Ilmanen1995
