module

public import LeanGeometry.Ilmanen1995.PlanePatchOverlap
public import LeanGeometry.Ilmanen1995.ExtendedPrincipalPlaneGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exhaustion of a smaller support ball by a single graph -/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set Metric Filter
open scoped Topology

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p q : E} {s η L : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}

private theorem connected_patch_subset
    (hc : HasLocalUnitSheets W θ p s η V) (hg : HasSurfaceTangentGraph W A θ τ)
    (j : Fin m) (hL : 0 < L) (hsub : ball q L ⊆ ball p s)
    (e : Fin 2 → E) {g : P → E} {X : Set E}
    (h₁ : IsPlaneShrinkerGraphOn e g (ball (planeCoords e q) (3*L)))
    (hi₁ : g '' ball (planeCoords e q) (3*L) ⊆ (surfaceVarifoldMass (V j)).support)
    (hs₁ : ∀ y ∈ ball (planeCoords e q) (3 * L), ‖D g y - planeLift e‖ ≤ quantitativeCGrad)
    (hX : X ⊆ (surfaceVarifoldMass (V j)).support ∩ ball q L)
    (hconn : IsPreconnected X)
    (hmeet : ((g '' closedBall (planeCoords e q) (13 * L / 20)) ∩ X).Nonempty) :
    X ⊆ g '' ball (planeCoords e q) (3 * L) := by
  let F := g
  let z := planeCoords e q
  let C := F '' closedBall z (2 * L)
  have hball : closedBall z (2 * L) ⊆ ball z (3 * L) := closedBall_subset_ball (by linarith)
  have hF := h₁.2.1.continuousOn
  have hC : IsClosed C :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hF.mono hball)).isClosed
  have hproj (x : E) (hx : x ∈ X) : planeCoords e x ∈ closedBall z (2 * L) := by
    have h := norm_planeCoords_le h₁.1 (x-q)
    rw [map_sub] at h
    rw [mem_closedBall, dist_eq_norm]
    exact h.trans (by linarith [mem_ball.mp (hX hx).2, dist_eq_norm x q])
  have hOpen (x : E) (hx : x ∈ X) (hxC : x ∈ C) : x ∈ interior (Xᶜ ∪ C) := by
    obtain ⟨y, hy, hxy⟩ := hxC
    have htr := h₁.mem_transverse e isOpen_ball hi₁ (hball hy)
      ((h₁.differential_le isOpen_ball (hball hy) (hs₁ _ (hball hy))).trans (by norm_num))
    change F y ∈ _ at htr
    rw [hxy] at htr
    have hxo := hc.smooth_graph hg j ⟨(hX hx).1, hsub (hX hx).2⟩
    obtain ⟨B, _, _, hB, hinj, _⟩ := hxo.transverse_plane_graph e h₁.1 (subset_closure htr)
    have hEq : F (planeCoords e x) = x := by
      rw [← hxy, show planeCoords e (F y) = y from h₁.2.2.1 y (hball hy)]
    have hnear : ContinuousAt (F ∘ planeCoords e) x :=
      (hF.continuousAt (isOpen_ball.mem_nhds (hball (hproj x hx)))).comp
        (planeCoords e).continuous.continuousAt
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hB, hnear.preimage_mem_nhds (by rw [comp_apply, hEq]; exact hB :
      B ∈ 𝓝 ((F ∘ planeCoords e) x))] with w hw hw'
    by_cases hwX : w ∈ X
    · have he : F (planeCoords e w) = w :=
        hinj ⟨hi₁ (mem_image_of_mem _ (hball (hproj w hwX))), hw'⟩ ⟨(hX hwX).1, hw⟩
          (h₁.2.2.1 _ (hball (hproj w hwX)))
      exact Or.inr ⟨_, hproj w hwX, he⟩
    · exact Or.inl hwX
  have hxc : (X ∩ interior (Xᶜ ∪ C)).Nonempty := by
    obtain ⟨x, hx, hxX⟩ := hmeet
    exact ⟨x, hxX, hOpen x hxX (image_mono (closedBall_subset_closedBall
      (by linarith : 13 * L / 20 ≤ 2 * L)) hx)⟩
  refine Subset.trans (b := C) ?_ (image_mono hball)
  intro x hx
  by_contra hn
  have hcover : X ⊆ interior (Xᶜ ∪ C) ∪ Cᶜ :=
    fun y hy ↦ (em (y ∈ C)).imp (hOpen y hy) id
  obtain ⟨w, hw, hw', hwc⟩ := hconn _ _ isOpen_interior hC.isOpen_compl hcover hxc ⟨x,hx,hn⟩
  exact hwc ((interior_subset hw').resolve_left (not_not.mpr hw))

/-- A small-slope graph contains the whole support in the smaller ambient
ball, provided comparable graph patches exist through all points there. -/
public theorem HasLocalUnitSheets.support_subset_plane_graph
    (hc : HasLocalUnitSheets W θ p s η V) (hg : HasSurfaceTangentGraph W A θ τ)
    (j : Fin m) (hη : η ≤ 1/20) (hL : L ∈ Ioc 0 s) (hsub : ball q L ⊆ ball p s)
    (e : Fin 2 → E) {g : P → E}
    (he : g (planeCoords e q) = q)
    (h₁ : IsPlaneShrinkerGraphOn e g (ball (planeCoords e q) (3*L)))
    (hi₁ : g '' ball (planeCoords e q) (3*L) ⊆ (surfaceVarifoldMass (V j)).support)
    (hs₁ : ∀ y ∈ ball (planeCoords e q) (3 * L), ‖D g y - planeLift e‖ ≤ quantitativeCGrad)
    (hpatch : ∀ x ∈ (surfaceVarifoldMass (V j)).support ∩ ball q (L/100),
      ∃ (f : Fin 2 → E) (u : P → E),
        let w := planeCoords f x
        u w = x ∧ IsPlaneShrinkerGraphOn f u (ball w (3*L)) ∧
        u '' ball w (3*L) ⊆ (surfaceVarifoldMass (V j)).support ∧
        ∀ y ∈ ball w (3 * L), ‖D u y - planeLift f‖ ≤ quantitativeCGrad) :
    (surfaceVarifoldMass (V j)).support ∩ ball q (L/100) ⊆
      g '' ball (planeCoords e q) (3*L) := by
  intro x hx
  obtain ⟨f, u, hf, h₂, hi₂, hs₂⟩ := hpatch x hx
  have ht := hL.1
  have hd : dist (u (planeCoords f x)) q < L/100 := by
    rw [hf]; exact mem_ball.mp hx.2
  have hB : closedBall (planeCoords f x) (13 * L / 20) ⊆ ball (planeCoords f x) (3 * L) :=
    closedBall_subset_ball (by linarith)
  have hmeet := hc.plane_patches_inter hg j hη hL hsub h₁ h₂ hi₁ hi₂ hs₁ hs₂
    (by rw [he, dist_self]; positivity) hd
  have hconn := isPreconnected_closedBall.image _
    (h₂.2.1.continuousOn.mono hB)
  have hxt := connected_patch_subset hc hg j ht hsub e h₁ hi₁ hs₁
    (subset_inter ((image_mono hB).trans hi₂) (h₂.square_subset ht hs₂ hd)) hconn hmeet
  exact hxt ⟨_, mem_closedBall_self (by positivity), hf⟩

variable {δ : ℝ}

private theorem plane_patch
    (hc : HasLocalUnitSheets W θ p s η V) (hg : HasSurfaceTangentGraph W A θ τ)
    (j : Fin m) (hδ : δ ≤ 1/512)
    (hcurv : ∀ x ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/4),
      s * supportMaxNormalCurvature (surfaceVarifoldMass (V j)).support x ≤ 2048 * δ)
    (hq : q ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/6)) :
    ∃ (e : Fin 2 → E) (F : P → E),
      let z := planeCoords e q
      let Ω := ball z (3*(s/1024))
      F z = q ∧ D F z = planeLift e ∧ IsPlaneShrinkerGraphOn e F Ω ∧
      F '' Ω ⊆ (surfaceVarifoldMass (V j)).support ∧
      (∀ y ∈ Ω, ‖D F y - planeLift e‖ ≤ quantitativeCGrad) ∧
      ∀ y ∈ Ω, s * ‖D (D F) y‖ ≤ 8192 * δ := by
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
  have hpatch (x) (hx : x ∈ S ∩ ball q (8*L)) :=
    hc.smooth_graph hg j ⟨hx.1, hsub' hx.2⟩
  have hrough (x) (hx : x ∈ S ∩ ball q (8*L)) : supportMaxNormalCurvature S x ≤ 2*k := by
    apply le_of_mul_le_mul_left _ hs
    have he : s * (2 * k) = 8 := by unfold k; field_simp; ring
    linarith only [hcurv x ⟨hx.1, hsub hx.2⟩, hδ, he]
  obtain ⟨e, F, hp, hz, hF, hi, _, hb⟩ :=
    (hpatch q ⟨hq.1, mem_ball_self (by positivity)⟩).exists_extended_principal_plane_graph
      hL hk hcap hpatch hrough
  refine ⟨e, F, hp, hz, hF, hi, fun y hy ↦ (hb y hy).1, ?_⟩
  intro y hy
  obtain ⟨hslope, hdist, _⟩ := hb y hy
  have hy' : F y ∈ S ∩ ball q (8*L) :=
    ⟨hi (mem_image_of_mem _ hy), mem_ball.mpr (by linarith only [hdist, hL])⟩
  have hh := hF.hessian_le isOpen_ball hy hslope
  rw [(hpatch _ hy').chartMaxNormalCurvature_eq
    (hF.2.1.contDiffAt (isOpen_ball.mem_nhds hy)) (hF.injective_fderiv isOpen_ball hy)
    ((isOpen_ball.eventually_mem hy).mono fun _ hw ↦ hi (mem_image_of_mem _ hw))] at hh
  linarith only [mul_le_mul_of_nonneg_left hh hs.le, hcurv _ ⟨hy'.1, hsub hy'.2⟩]

/-- Whole-sheet tangent coordinates of dimension two in arbitrary ambient
dimension. The curvature hypothesis is used on the larger interior ball,
so that a competing patch through any nearby point has the same size. -/
public theorem HasLocalUnitSheets.prescribed_plane_graph_of_curvature
    (hc : HasLocalUnitSheets W θ p s η V) (hg : HasSurfaceTangentGraph W A θ τ)
    (j : Fin m) (hη : η ≤ 1/20) (hδ : δ ≤ 1/512)
    (hcurv : ∀ x ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/4),
      s * supportMaxNormalCurvature (surfaceVarifoldMass (V j)).support x ≤ 2048 * δ)
    (hq : q ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/8)) :
    ∃ (e : Fin 2 → E) (F : P → E),
      let z := planeCoords e q
      let Ω := ball z (3*(s/1024))
      F z = q ∧ D F z = planeLift e ∧ IsPlaneShrinkerGraphOn e F Ω ∧
      F '' Ω ⊆ (surfaceVarifoldMass (V j)).support ∧
      (∀ y ∈ Ω, ‖D F y - planeLift e‖ ≤ quantitativeCGrad) ∧
      (∀ y ∈ Ω, s * ‖D (D F) y‖ ≤ 8192 * δ) ∧
      (surfaceVarifoldMass (V j)).support ∩ ball q (s/102400) ⊆ F '' Ω := by
  have hs := hc.1
  obtain ⟨e, F, hp, hz, hF, hi, hslope, hH⟩ :=
    plane_patch hc hg j hδ hcurv ⟨hq.1, ball_subset_ball (by linarith : s/8 ≤ s/6) hq.2⟩
  refine ⟨e, F, hp, hz, hF, hi, hslope, hH, ?_⟩
  rw [show s / 102400 = s / 1024 / 100 by ring]
  refine hc.support_subset_plane_graph hg j hη ⟨by positivity, by linarith⟩ ?_ e hp hF hi hslope ?_
  · intro x hx
    rw [mem_ball]
    linarith [dist_triangle x q p, mem_ball.mp hx, mem_ball.mp hq.2]
  · intro x hx
    have hx' : x ∈ ball p (s/6) := mem_ball.mpr (by
      linarith [dist_triangle x q p, mem_ball.mp hx.2, mem_ball.mp hq.2])
    obtain ⟨f, G, he, _, hc', hi', hsl, _⟩ :=
      plane_patch hc hg j hδ hcurv ⟨hx.1, hx'⟩
    exact ⟨f, G, he, hc', hi', hsl⟩

end LeanGeometry.Ilmanen1995
