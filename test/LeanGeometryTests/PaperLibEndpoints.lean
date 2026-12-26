module

import PaperLib.Geometry.BrakkeFlow.IntegralBrakkeFlow
import PaperLib.Geometry.GeometricFlow.MeanCurvatureFlows
import PaperLib.Geometry.Riemannian.SubmanifoldVariation.FirstVariation
import LeanGeometry
import LeanGeometry.Compat.Grassmannian.PaperLib
import LeanGeometry.Compat.Varifold.Stationary
import LeanGeometry.Compat.Brakke.PaperLib
import Mathlib.Util.AssertNoSorry

/-! Reverse the PaperLibSmoke import order and check signs, time domains and endpoints. -/

open Manifold MeasureTheory Module Set
open scoped ContDiff Manifold

section Projection

open LeanGeometry LeanGeometry.Compat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

example (P Q : OpenGA.Grassmannian E m) :
    dist (projectionGrassmannianEquiv E m P) (projectionGrassmannianEquiv E m Q) =
      ‖P.projection - Q.projection‖ :=
  ((projectionGrassmannianEquiv E m).isometry.dist_eq P Q).trans (P.dist_eq Q)

example (V : Measure (E × OpenGA.Grassmannian E m)) (X : E → E) :
    varifoldFirstVariation (toPaperLib V) X = GMT.Varifold.firstVariation V X :=
  toPaperLib_firstVariation V X

example {V : Measure (E × OpenGA.Grassmannian E m)} {U : Set E} {x : E} {r s R : ℝ}
    (h : GMT.Varifold.IsStationaryOn U V) (hU : Metric.closedBall x R ⊆ U)
    (hr : 0 < r) (hrs : r ≤ s) (hs : s < R) :
    varifoldVolumeRatio m (toPaperLib V) x r ≤ GMT.massRatio m (GMT.Varifold.weight V) x s := by
  rw [toPaperLib_volumeRatio]
  exact monotoneOn_massRatio_of_stationary h hU ⟨hr, hrs.trans_lt hs⟩ ⟨hr.trans_le hrs, hs⟩ hrs

-- Local finiteness holds at both endpoints. Integrality of slices only holds a.e.
example {I : Set ℝ} {μ : ℝ → Measure E} {a b : ℝ}
    (h : MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn m univ I μ)
    (hab : a ≤ b) (hi : Icc a b ⊆ I) :
    MeasureTheory.IsIntegralBrakkeFlowOn m (Icc a b) μ ∧
      IsLocallyFiniteMeasure (μ a) ∧ IsLocallyFiniteMeasure (μ b) := by
  have hsub := (toPaperLib_brakke h).mono hi
  have hfin := (MeasureTheory.isIntegralBrakkeFlowOn_iff.mp hsub).1
  exact ⟨hsub, hfin a (left_mem_Icc.mpr hab), hfin b (right_mem_Icc.mpr hab)⟩

end Projection

section Sphere

open PaperLib.CurvatureFlows

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (finrank ℝ E = n + 1)]

-- A closed interval strictly before extinction works. Freezing the radius does not.
example (hn : 1 ≤ n) {R a b : ℝ} (hR : 0 < R) (hab : a ≤ b)
    (hb : b < R ^ 2 / (2 * (n : ℝ))) :
    IsSmoothMeanCurvatureFlowOn (𝓡 n) 𝓘(ℝ, E)
      (fun (t : ℝ) (p : Metric.sphere (0 : E) 1) ↦ Real.sqrt (R ^ 2 - 2 * (n : ℝ) * t) • (p : E))
      (Icc a b) ∧
    ¬ IsSmoothMeanCurvatureFlowOn (𝓡 n) 𝓘(ℝ, E)
      (fun (_ : ℝ) (p : Metric.sphere (0 : E) 1) ↦ R • (p : E)) (Icc a b) :=
  ⟨(isSmoothMeanCurvatureFlowOn_shrinkingSphere hn R).mono (fun _ ht ↦ ht.2.trans_lt hb),
    not_isSmoothMeanCurvatureFlowOn_static_sphere hn hR (nonempty_Icc.mpr hab)⟩

end Sphere

section Volume

open PaperLib.Geometry.Riemannian.SubmanifoldVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {X : ℝ → M → F} {U : Set ℝ}

example (h : IsMeanCurvatureFlowOn (I := I) X U) {a b : ℝ}
    (hab : a ≤ b) (hi : Icc a b ⊆ U) :
    let slice : ∀ t ∈ U, ContMDiff I 𝓘(ℝ, F) ∞ (X t) := fun _ ht ↦
      h.smooth.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨ht, trivial⟩
    let area (t : ℝ) (ht : t ∈ U) := inducedTotalVolume I M (X t) (slice t ht) (h.immersion t ht)
    area b (hi (right_mem_Icc.mpr hab)) ≤ area a (hi (left_mem_Icc.mpr hab)) :=
  h.inducedTotalVolume_antitone hab hi

-- Reverse the velocity relative to curvature and the sign of the derivative flips.
example [DecidablePred (· ∈ U)] (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (hX : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ (Function.uncurry X) (U ×ˢ univ))
    (hi : ∀ τ ∈ U, ∀ x : M, Function.Injective (mvfderiv I (X τ) x)) (α : ℝ) :
    let slice : ∀ τ ∈ U, ContMDiff I 𝓘(ℝ, F) ∞ (X τ) := fun _ hτ ↦
      hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩
    let Ht := inducedMeanCurvature I (X t) (slice t ht) (hi t ht)
    let area := fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume I M (X τ) (slice τ hτ) (hi τ hτ) else 0
    (∀ x, variationVelocity X t x = α • Ht x) → (∃ x, Ht x ≠ 0) →
      (0 < α → deriv area t < 0) ∧ (α < 0 → 0 < deriv area t) := by
  intro slice Ht area hv hn
  have hf (x : M) : variationVelocity X t x = α • Ht x + (0 : M → F) x := by simp [hv]
  exact ⟨fun hp ↦ deriv_inducedTotalVolume_neg_of_smul_meanCurvature_add hU ht hX hi hp 0 hf
      (fun _ ↦ inner_zero_right _) hn,
    fun hm ↦ deriv_inducedTotalVolume_pos_of_smul_meanCurvature_add hU ht hX hi hm 0 hf
      (fun _ ↦ inner_zero_right _) hn⟩

end Volume

assert_no_sorry MeasureTheory.isIntegralBrakkeFlowOn_iff
assert_no_sorry PaperLib.CurvatureFlows.not_isSmoothMeanCurvatureFlowOn_static_sphere
assert_no_sorry PaperLib.Geometry.Riemannian.SubmanifoldVariation.IsMeanCurvatureFlowOn.inducedTotalVolume_antitone
assert_no_sorry PaperLib.Geometry.Riemannian.SubmanifoldVariation.deriv_inducedTotalVolume_neg_of_smul_meanCurvature_add
assert_no_sorry PaperLib.Geometry.Riemannian.SubmanifoldVariation.deriv_inducedTotalVolume_pos_of_smul_meanCurvature_add
