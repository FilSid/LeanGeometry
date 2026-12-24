module

import Mathlib.Util.AssertNoSorry
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Topology.VectorBundle.Complement
import LeanGeometry.MeanCurvatureFlow.Material
import LeanGeometry.GMT.Varifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.MFDeriv.Basic

/-!
A fixed time in the domain may be an endpoint. Pushforward counts sheets.
These tests make no claim of rectifiability or unit multiplicity of the image.
-/

open LeanGeometry.GMT.MeanCurvatureFlow LeanGeometry.GMT.Varifold MeasureTheory
open scoped Manifold ContDiff

local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P]
  [IsManifold 𝓘(ℝ, V(n)) ∞ P] [CompactSpace P] [MeasurableSpace P] [BorelSpace P]
  {I : Set ℝ} (A : GeneralSmoothFlow n P I) {t : ℝ} (ht : t ∈ I)
  {T : P → OpenGA.Grassmannian V(n+1) n}

include ht in
theorem weight_map_position_of_aemeasurable (hT : AEMeasurable T (A.inducedArea t)) :
    weight ((A.inducedArea t).map (fun p ↦ (A.position (t, p), T p))) =
      (A.inducedArea t).map (fun p ↦ A.position (t, p)) := by
  have hc : Continuous (fun p ↦ A.position (t, p)) :=
    A.smooth_position.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨ht, Set.mem_univ _⟩)
  exact Measure.fst_map_prodMk₀ hc.measurable.aemeasurable hT

assert_no_sorry weight_map_position_of_aemeasurable

include ht in
theorem exists_continuous_slice_plane :
    ∃ T : P → OpenGA.Grassmannian V(n+1) n, Continuous T ∧
      (∀ p, (T p).plane = (mvfderiv 𝓘(ℝ, V(n)) (fun q ↦ A.position (t, q)) p).range) ∧
      weight ((A.inducedArea t).map (fun p ↦ (A.position (t, p), T p))) =
        (A.inducedArea t).map (fun p ↦ A.position (t, p)) := by
  let F := fun p ↦ A.position (t, p)
  let j := mvfderiv 𝓘(ℝ, V(n)) F
  have hi : ∀ p, Function.Injective (j p) := fun p ↦
    TauCeti.injective_mvfderiv_iff.mpr ((A.immersion t ht).mfderiv_injective (by simp) p)
  have hj : Continuous (fun v : TangentBundle 𝓘(ℝ, V(n)) P ↦ j v.1 v.2) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V(n+1))).continuous.snd.comp
      ((A.immersion t ht).contMDiff.continuous_tangentMap (by simp))
  let T : P → OpenGA.Grassmannian V(n+1) n := fun p ↦
    ⟨(j p).range, (LinearMap.finrank_range_of_inj (f := (j p).toLinearMap) (hi p)).trans
      ((VectorBundle.finrank_eq ℝ V(n) (TangentSpace 𝓘(ℝ, V(n)) (M := P)) p).trans
        finrank_euclideanSpace_fin)⟩
  have hc : Continuous T := by
    apply OpenGA.Grassmannian.isometry_projection.isEmbedding.isInducing.continuous_iff.mpr
    exact TauCeti.continuous_bundle_range_starProjection (F := V(n)) j hj hi
  exact ⟨T, hc, fun _ ↦ rfl, weight_map_position_of_aemeasurable A ht hc.measurable.aemeasurable⟩

assert_no_sorry exists_continuous_slice_plane

open LeanGeometry.Huisken1990
include ht in
omit [CompactSpace P] [BorelSpace P] in
theorem slice_plane_eq_chart_range
    (B : SmoothMaterialCover n P) (i : Fin B.count) (x : Fin n → ℝ)
    (hT : ∀ p, (T p).plane = (mvfderiv 𝓘(ℝ, V(n)) (fun q ↦ A.position (t, q)) p).range) :
    (T (B.coords.chart i x)).plane =
      (fderiv ℝ ((fun p ↦ A.position (t, p)) ∘ B.coords.chart i) x).range := by
  obtain ⟨u, hl, hu⟩ := B.smooth_inverse i
  have hg := (hu.contMDiffAt ((B.open_chart i).isOpen_range.mem_nhds
    (Set.mem_range_self x))).mdifferentiableAt (by simp)
  have hf := (B.smooth_chart i).mdifferentiable (by simp) x
  have hi := TauCeti.mfderiv_injective_of_leftInverse hg hf hl
  have hs := (TauCeti.isInvertible_mfderiv_of_injective (by simp) hi).surjective
  have hc := mvfderiv_comp x ((A.immersion t ht).contMDiff.mdifferentiable (by simp) _) hf
  rw [mvfderiv_eq_fderiv] at hc
  rw [hT]
  have hr := congrArg (fun L ↦ L.range) hc
  let F := fun p ↦ A.position (t,p)
  let c := B.coords.chart i
  let S := mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, V(n)) c x
  let U := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap
  have h₁ := LinearMap.range_comp_of_range_eq_top (mvfderiv 𝓘(ℝ, V(n)) F (c x)).toLinearMap
    ((LinearMap.range_eq_top (f := S.toLinearMap)).mpr hs)
  have h₂ := LinearMap.range_comp_of_range_eq_top (fderiv ℝ (F ∘ c) x).toLinearMap
    ((LinearMap.range_eq_top (f := U.toLinearMap)).mpr
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).surjective)
  exact h₁.symm.trans (hr.symm.trans h₂)

assert_no_sorry slice_plane_eq_chart_range
