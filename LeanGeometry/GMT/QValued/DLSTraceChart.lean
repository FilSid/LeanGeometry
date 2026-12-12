module

public import LeanGeometry.GMT.QValued.Sobolev
public import TauCeti.Analysis.Sobolev.Trace.HalfSpace
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
public import TauCeti.Analysis.Calculus.GraphFlattening

/-! # Volume-preserving boundary charts for the Dirichlet problem

The model is the Euclidean half-space. Flattening a rotated Lipschitz
epigraph gives a chart with a common Lipschitz constant in both directions.
The pullback acts on Sobolev functions and preserves the zero-trace condition
in both directions. No boundary trace is assumed in the definition of a chart.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory TopologicalSpace TauCeti Set
open scoped NNReal ENNReal

/-- A bi-Lipschitz, volume-preserving change of coordinates from the ambient
space of the standard half-space. The inverse is recorded explicitly. -/
structure DLSTraceChart (n : ℕ) where
  e : WithLp 2 (ℝ × Source n) ≃ₜ Source (n+1)
  K : ℝ≥0
  one_le : 1 ≤ K
  lip : LipschitzWith K e
  lip_symm : LipschitzWith K e.symm
  mp : MeasurePreserving e volume volume
  mp_symm : MeasurePreserving e.symm volume volume

namespace DLSTraceChart
variable {n : ℕ} (c : DLSTraceChart n)

local notation "H" => WithLp 2 (ℝ × Source n)
local notation "U" => normalHalfSpace (E := Source n) 0

/-- The domain in physical coordinates corresponding to the model half-space. -/
@[expose] def domain : Opens (Source (n+1)) :=
  ⟨c.e '' (U : Set H), c.e.isOpenMap _ (U).isOpen⟩

/-- Parametrization of the boundary by its tangential coordinates. -/
@[expose] def boundary (y : Source n) : Source (n+1) :=
  c.e (WithLp.toLp 2 (0,y))

/-- Tangential coordinates in the chart. -/
@[expose] def project (y : Source (n+1)) : Source n := (c.e.symm y).snd

@[simp] theorem project_boundary (y : Source n) : c.project (c.boundary y) = y := by
  rw [project,boundary,c.e.symm_apply_apply]
  rfl

theorem lip_boundary : LipschitzWith c.K c.boundary := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [boundary, WithLp.dist_toLp_snd] using
    c.lip.dist_le_mul (WithLp.toLp 2 (0,x)) (WithLp.toLp 2 (0,y))

theorem lip_project : LipschitzWith c.K c.project :=
  LipschitzWith.of_dist_le_mul fun x y =>
    (WithLp.dist_snd_le _ _).trans (c.lip_symm.dist_le_mul x y)

theorem preimage_domain : (U : Set H) = c.e ⁻¹' (c.domain : Set (Source (n+1))) :=
  (c.e.preimage_image _).symm

theorem domain_eq_preimage : (c.domain : Set (Source (n+1))) = c.e.symm ⁻¹' (U : Set H) :=
  c.e.image_eq_preimage_symm _

@[simp] theorem mem_domain (x : Source (n+1)) : x ∈ c.domain ↔ 0 < (c.e.symm x).fst := by
  change x ∈ (c.domain : Set (Source (n+1))) ↔ _
  rw [c.domain_eq_preimage,mem_preimage]
  exact mem_normalHalfSpace 0 (c.e.symm x)

theorem frontier_domain :
    frontier (c.domain : Set (Source (n+1))) = Set.range c.boundary := by
  let π : H → ℝ := Prod.fst ∘ WithLp.homeomorphProd 2 ℝ (Source n)
  have hπ : IsOpenMap π := isOpenMap_fst.comp (WithLp.homeomorphProd 2 ℝ _).isOpenMap
  have hc : Continuous π := continuous_fst.comp (WithLp.homeomorphProd 2 ℝ _).continuous
  have hu : (U : Set H) = π ⁻¹' Ioi 0 := Set.ext fun x => mem_normalHalfSpace 0 x
  change frontier (c.e '' (U : Set H)) = _
  rw [hu]
  rw [← c.e.image_frontier,← hπ.preimage_frontier_eq_frontier_preimage hc,frontier_Ioi]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    have he : z.fst = 0 := hz
    refine ⟨z.snd,congrArg c.e ?_⟩
    rw [← he]
    rfl
  · rintro ⟨y,rfl⟩
    exact ⟨WithLp.toLp 2 (0,y),rfl,rfl⟩

/-- Flattening a scalar first-order Sobolev function. -/
def pull : W1p volume c.domain 2 →L[ℝ] W1p volume U 2 :=
  W1p.compMeasurePreservingL (M := c.K) c.mp c.preimage_domain
    c.lip.locallyLipschitz.locallyLipschitzOn
    (fun _ _ => norm_fderiv_le_of_lipschitz ℝ c.lip)

theorem pull_value (w : W1p volume c.domain 2) :
    (W1p.valueL (c.pull w) : H → ℝ) =ᵐ[volume.restrict (U : Set H)]
      fun x => W1p.valueL w (c.e x) := by
  simp only [W1p.valueL_apply,pull]
  exact W1p.value_compMeasurePreservingL_ae _ _ _ _ w

/-- Pullback detects membership in the closure of the test functions. -/
theorem pull_mem_iff (w : W1p volume c.domain 2) :
    c.pull w ∈ w1p0Submodule volume U 2 ↔ w ∈ w1p0Submodule volume c.domain 2 := by
  unfold pull
  constructor
  · intro h
    have hi := W1p.compMeasurePreservingL_mem_w1p0Submodule (M := c.K)
      (by simp) c.e.symm.isProperMap c.mp_symm c.domain_eq_preimage
      c.lip_symm.locallyLipschitz.locallyLipschitzOn
      (fun _ _ => norm_fderiv_le_of_lipschitz ℝ c.lip_symm) h
    rwa [W1p.compMeasurePreservingL_compMeasurePreservingL _ _ _ _ _ _ _ _
      (fun x _ => c.e.apply_symm_apply x)] at hi
  · exact W1p.compMeasurePreservingL_mem_w1p0Submodule (by simp) c.e.isProperMap _ _ _ _

/-- A graph in arbitrary orthonormal coordinates gives a volume-preserving chart. -/
def ofGraph (A : H ≃ₗᵢ[ℝ] Source (n+1)) {φ : Source n → ℝ} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) : DLSTraceChart n where
  e := (graphFlattening φ hφ.continuous).symm.trans A.toHomeomorph
  K := 1 + L
  one_le := le_add_of_nonneg_right (by simp)
  lip := by
    have h := A.isometry.lipschitzWith.comp (lipschitzWith_graphFlattening_symm hφ)
    rw [one_mul] at h
    exact h
  lip_symm := by
    have h := (lipschitzWith_graphFlattening hφ).comp A.symm.isometry.lipschitzWith
    rw [mul_one] at h
    exact h
  mp := A.measurePreserving.comp (measurePreserving_graphFlattening_symm φ hφ.continuous)
  mp_symm := (measurePreserving_graphFlattening φ hφ.continuous).comp A.symm.measurePreserving

theorem mem_ofGraph_domain (A : H ≃ₗᵢ[ℝ] Source (n+1)) {φ : Source n → ℝ} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) (x : Source (n+1)) :
    x ∈ (ofGraph A hφ).domain ↔ φ (A.symm x).snd < (A.symm x).fst := by
  rw [mem_domain]
  change 0 < (graphFlattening φ hφ.continuous (A.symm x)).fst ↔ _
  rw [graphFlattening_apply,WithLp.toLp_fst,sub_pos]

end DLSTraceChart
end LeanGeometry.QValued
