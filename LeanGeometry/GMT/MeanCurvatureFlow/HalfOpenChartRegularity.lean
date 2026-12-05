module

public import LeanGeometry.GMT.MeanCurvatureFlow.GeneralFlowCharts
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Material chart regularity on a one-sided time domain

The formulas below only use the specified time set.  In particular, for a
half-open initial interval they require no smooth flow at earlier times.
-/

namespace LeanGeometry.GMT.MeanCurvatureFlow

open Set Filter Function
open scoped Topology

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial smoothness of each slice uses only the stated time domain. -/
public theorem slice_contDiff {S : Set ℝ} {F : ℝ × X → E}
    (hF : ContDiffOn ℝ 2 F (S ×ˢ univ)) {t : ℝ} (ht : t ∈ S) :
    ContDiff ℝ 2 (fun x ↦ F (t,x)) := by
  exact hF.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ ↦ ⟨ht, trivial⟩)

/-- At any regular time domain, restricted spacetime differential in a spatial
 direction agrees with the ordinary differential of the spatial slice. -/
public theorem slice_fderiv_eq_fderivWithin {S : Set ℝ} {F : ℝ × X → E}
    (hF : ContDiffOn ℝ 2 F (S ×ˢ univ)) {t : ℝ} (ht : t ∈ S) (x v : X) :
    fderiv ℝ (fun x ↦ F (t,x)) x v =
      fderivWithin ℝ F (S ×ˢ univ) (t,x) (0,v) := by
  have hDF := (hF.differentiableOn (by norm_num) (t,x) ⟨ht,trivial⟩).hasFDerivWithinAt
  have h := hDF.comp_hasFDerivAt x (hasFDerivAt_prodMk_right t x)
    (Eventually.of_forall (fun _ ↦ (show (t,_) ∈ S ×ˢ (univ : Set X) from ⟨ht,trivial⟩)))
  exact DFunLike.congr_fun h.fderiv v

/-- For a set of unique differentiability, the ordinary spatial slice
differentials jointly depend continuously on the restricted time and point. -/
public theorem continuousOn_slice_fderiv {S : Set ℝ} (hS : UniqueDiffOn ℝ S) {F : ℝ × X → E}
    (hF : ContDiffOn ℝ 2 F (S ×ˢ univ)) (v : X) :
    ContinuousOn (fun z : ℝ × X ↦ fderiv ℝ (fun x ↦ F (z.1,x)) z.2 v) (S ×ˢ univ) := by
  have h := (hF.continuousOn_fderivWithin (hS.prod uniqueDiffOn_univ) (by norm_num)).clm_apply
    (continuousOn_const (c := ((0,v) : ℝ × X)))
  exact h.congr fun z hz ↦ (slice_fderiv_eq_fderivWithin hF hz.1 z.2 v)

/-- The complete linear spatial differential depends continuously on the
restricted time and position. -/
public theorem continuousOn_slice_fderiv_map {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {F : ℝ × X → E} (hF : ContDiffOn ℝ 2 F (S ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × X ↦ fderiv ℝ (fun x ↦ F (z.1,x)) z.2) (S ×ˢ univ) := by
  have h := (hF.continuousOn_fderivWithin (hS.prod uniqueDiffOn_univ) (by norm_num)).clm_comp
    (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ X))
  apply h.congr
  intro z hz
  ext v
  exact slice_fderiv_eq_fderivWithin hF hz.1 z.2 v

open scoped Manifold ContDiff

/-- Pulling a one-sided smooth material map back through a smooth chart
preserves regularity on the same half-open time domain. -/
public theorem material_chart_contDiffOn {n : ℕ} {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
    {S : Set ℝ} {F : ℝ × P → E} {c : (Fin n → ℝ) → P}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      𝓘(ℝ, E) 2 F (S ×ˢ univ))
    (hc : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 c) :
    ContDiffOn ℝ 2 (fun z : ℝ × (Fin n → ℝ) ↦ F (z.1, c z.2)) (S ×ˢ univ) := by
  have hg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 2
      (fun z : ℝ × (Fin n → ℝ) ↦ (z.1, c z.2)) (S ×ˢ univ) :=
    (contMDiff_id.prodMap hc).contMDiffOn
  have h := hF.comp hg (fun _ hz ↦ ⟨hz.1, trivial⟩)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact contMDiffOn_iff_contDiffOn.mp h

end LeanGeometry.GMT.MeanCurvatureFlow
