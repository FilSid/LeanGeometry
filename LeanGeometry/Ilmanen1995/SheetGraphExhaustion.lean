module

public import LeanGeometry.Ilmanen1995.SheetPatchOverlap
public import LeanGeometry.Ilmanen1995.TransverseComponentGraphs
import LeanGeometry.Ilmanen1995.EmbeddedRegularLocusSheetCount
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
    (e : OrthonormalBasis (Fin 3) ℝ E) {g : P → ℝ} {X : Set E}
    (h₁ : ContDiffOn ℝ 1 g (ball (frameCoord e q) (3*L)))
    (hi₁ : frameGraphParam e g '' ball (frameCoord e q) (3*L) ⊆ (surfaceVarifoldMass (V j)).support)
    (hs₁ : ∀ y ∈ ball (frameCoord e q) (3 * L), ‖D g y‖ ≤ quantitativeCGrad)
    (hX : X ⊆ (surfaceVarifoldMass (V j)).support ∩ ball q L)
    (hconn : IsPreconnected X)
    (hmeet : ((frameGraphParam e g '' closedBall (frameCoord e q) (13 * L / 20)) ∩ X).Nonempty) :
    X ⊆ frameGraphParam e g '' ball (frameCoord e q) (3 * L) := by
  let F := frameGraphParam e g
  let z := frameCoord e q
  let C := F '' closedBall z (2 * L)
  have hball : closedBall z (2 * L) ⊆ ball z (3 * L) := closedBall_subset_ball (by linarith)
  have hF := (contDiffOn_frameGraphParam e h₁).continuousOn
  have hC : IsClosed C :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hF.mono hball)).isClosed
  have hproj (x : E) (hx : x ∈ X) : frameCoord e x ∈ closedBall z (2 * L) := by
    have h := norm_frameCoord_le e (x-q)
    rw [map_sub] at h
    rw [mem_closedBall, dist_eq_norm]
    exact h.trans (by linarith [mem_ball.mp (hX hx).2, dist_eq_norm x q])
  have hOpen (x : E) (hx : x ∈ X) (hxC : x ∈ C) : x ∈ interior (Xᶜ ∪ C) := by
    obtain ⟨y, hy, hxy⟩ := hxC
    have htr := frameGraphParam_mem_transversePoints e isOpen_ball h₁ hi₁
      (hball hy) (hs₁ _ (hball hy))
    change F y ∈ _ at htr
    rw [hxy] at htr
    have hxo := hc.smooth_graph hg j ⟨(hX hx).1, hsub (hX hx).2⟩
    obtain ⟨B, _, _, hB, hinj, _⟩ := hxo.transverse_graph e (subset_closure htr)
    have hEq : F (frameCoord e x) = x := by
      rw [← hxy, show frameCoord e (F y) = y from frameCoord_graph_apply e g y]
    have hnear : ContinuousAt (F ∘ frameCoord e) x :=
      (hF.continuousAt (isOpen_ball.mem_nhds (hball (hproj x hx)))).comp
        (frameCoord e).continuous.continuousAt
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hB, hnear.preimage_mem_nhds (by rw [comp_apply, hEq]; exact hB :
      B ∈ 𝓝 ((F ∘ frameCoord e) x))] with w hw hw'
    by_cases hwX : w ∈ X
    · have he : F (frameCoord e w) = w :=
        hinj ⟨hi₁ (mem_image_of_mem _ (hball (hproj w hwX))), hw'⟩ ⟨(hX hwX).1, hw⟩
          (frameCoord_graph_apply e g _)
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
public theorem HasLocalUnitSheets.support_subset_graph
    (hc : HasLocalUnitSheets W θ p s η V) (hg : HasSurfaceTangentGraph W A θ τ)
    (j : Fin m) (hη : η ≤ 1/20) (hL : L ∈ Ioc 0 s) (hsub : ball q L ⊆ ball p s)
    (e : OrthonormalBasis (Fin 3) ℝ E) {g : P → ℝ}
    (he : frameGraphParam e g (frameCoord e q) = q)
    (h₁ : ContDiffOn ℝ 1 g (ball (frameCoord e q) (3*L)))
    (hi₁ : frameGraphParam e g '' ball (frameCoord e q) (3*L) ⊆ (surfaceVarifoldMass (V j)).support)
    (hs₁ : ∀ y ∈ ball (frameCoord e q) (3 * L), ‖D g y‖ ≤ quantitativeCGrad)
    (hpatch : ∀ x ∈ (surfaceVarifoldMass (V j)).support ∩ ball q (L/100),
      ∃ (f : OrthonormalBasis (Fin 3) ℝ E) (u : P → ℝ),
        let w := frameCoord f x
        frameGraphParam f u w = x ∧ ContDiffOn ℝ 1 u (ball w (3*L)) ∧
        frameGraphParam f u '' ball w (3*L) ⊆ (surfaceVarifoldMass (V j)).support ∧
        ∀ y ∈ ball w (3 * L), ‖D u y‖ ≤ quantitativeCGrad) :
    (surfaceVarifoldMass (V j)).support ∩ ball q (L/100) ⊆
      frameGraphParam e g '' ball (frameCoord e q) (3*L) := by
  intro x hx
  obtain ⟨f, u, hf, h₂, hi₂, hs₂⟩ := hpatch x hx
  have ht := hL.1
  have hd : dist (frameGraphParam f u (frameCoord f x)) q < L/100 := by
    rw [hf]; exact mem_ball.mp hx.2
  have hB : closedBall (frameCoord f x) (13 * L / 20) ⊆ ball (frameCoord f x) (3 * L) :=
    closedBall_subset_ball (by linarith)
  have hmeet := hc.graph_patches_inter hg j hη hL hsub e f h₁ h₂ hi₁ hi₂ hs₁ hs₂
    (by rw [he, dist_self]; positivity) hd
  have hconn := isPreconnected_closedBall.image _
    ((contDiffOn_frameGraphParam f h₂).continuousOn.mono hB)
  have hxt := connected_patch_subset hc hg j ht hsub e h₁ hi₁ hs₁
    (subset_inter ((image_mono hB).trans hi₂) (square_image_small f ht h₂ hs₂ hd)) hconn hmeet
  exact hxt ⟨_, mem_closedBall_self (by positivity), hf⟩

end LeanGeometry.Ilmanen1995
