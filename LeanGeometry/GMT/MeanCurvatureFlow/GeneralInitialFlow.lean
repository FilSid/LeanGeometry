module

public import LeanGeometry.GMT.MeanCurvatureFlow.GeneralFlow
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import LeanGeometry.GMT.MeanCurvatureFlow.HalfOpenChartRegularity
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # A mean curvature flow with a regular initial slice

The flow equation is imposed on the open time interval. At the initial time,
the immersion and its first spatial differential are continuous from within
the actual half-open time interval. The ambient position and its derivatives
outside that interval carry no extra requirements.
-/

namespace LeanGeometry.GMT.MeanCurvatureFlow

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

noncomputable section
local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "I(" n ")" => 𝓘(ℝ, V(n))
local notation "X(" n ")" => (Fin n → ℝ)
local notation "D(" n ")" => 𝓘(ℝ, X(n))

/-- A smooth mean curvature flow on `(a,b)` with an immersed initial slice
and its genuine one-sided jointly continuous first-order geometry on `[a,b)`.
The material coordinates are smooth charts, including a smooth local inverse.
No value at a time before `a` is constrained. -/
public structure GeneralInitialFlow (n : ℕ) (P : Type*) [TopologicalSpace P]
    [ChartedSpace V(n) P] [IsManifold I(n) ∞ P] (a b : ℝ)
    extends GeneralSmoothFlow n P (Ioo a b) where
  initial_immersion : Manifold.IsImmersion I(n) I(n+1) ∞ (fun p ↦ position (a,p))
  position_continuous : ContinuousOn position (Ico a b ×ˢ univ)
  chart_differential_continuous : ∀ (c : X(n) → P), ContMDiff D(n) I(n) ∞ c →
    IsOpenEmbedding c →
    (∃ u : P → X(n), LeftInverse u c ∧ ContMDiffOn I(n) D(n) ∞ u (range c)) →
    ContinuousOn (fun z : ℝ × X(n) ↦ fderiv ℝ (fun x ↦ position (z.1,c x)) z.2)
      (Ico a b ×ˢ univ)

namespace GeneralInitialFlow

variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P]
  [IsManifold I(n) ∞ P] {a b : ℝ} (A : GeneralInitialFlow n P a b)

/-- The usual one-sided smoothness of the spacetime immersion implies the
jointly continuous first-order geometry used by `GeneralInitialFlow`. This
construction uses the actual map on the half-open domain, with no extension
or flow equation at times before `a`. -/
@[expose] public def of_contMDiffOn (A : GeneralSmoothFlow n P (Ioo a b))
    (h : ContMDiffOn (𝓘(ℝ, ℝ).prod I(n)) I(n+1) ∞ A.position (Ico a b ×ˢ univ))
    (himm : Manifold.IsImmersion I(n) I(n+1) ∞ (fun p ↦ A.position (a,p))) :
    GeneralInitialFlow n P a b where
  toGeneralSmoothFlow := A
  initial_immersion := himm
  position_continuous := h.continuousOn
  chart_differential_continuous := by
    intro c hc _ _
    exact continuousOn_slice_fderiv_map (uniqueDiffOn_Ico a b)
      (material_chart_contDiffOn (h.of_le (by simp)) (hc.of_le (by simp)))

/-- The induced area is that of the actual material immersion, including
its initial slice. -/
@[expose] public def inducedArea [CompactSpace P] [MeasurableSpace P] [BorelSpace P]
    (t : ℝ) : Measure P := A.toGeneralSmoothFlow.inducedArea t

/-- Every actual slice in the half-open flow is immersed. -/
public theorem immersion_on {t : ℝ} (ht : t ∈ Ico a b) :
    Manifold.IsImmersion I(n) I(n+1) ∞ (fun p ↦ A.position (t,p)) := by
  rcases ht.1.eq_or_lt with rfl | hat
  · exact A.initial_immersion
  · exact A.immersion t ⟨hat,ht.2⟩

/-- A half-open slice is smooth in every material chart. -/
public theorem smooth_chart_position_on [MeasurableSpace P]
    (B : Huisken1990.SmoothMaterialCover n P) {t : ℝ} (ht : t ∈ Ico a b)
    (i : Fin B.count) : ContDiff ℝ ∞ ((fun p ↦ A.position (t,p)) ∘ B.coords.chart i) :=
  ((A.immersion_on ht).contMDiff.comp (B.smooth_chart i)).contDiff

/-- In a material cover the spatial derivative is jointly continuous up to
the initial time, without evaluating the flow before it. -/
public theorem chart_differential_continuous_cover [MeasurableSpace P]
    (B : Huisken1990.SmoothMaterialCover n P) (i : Fin B.count) :
    ContinuousOn (fun z : ℝ × X(n) ↦ fderiv ℝ
      (fun x ↦ A.position (z.1,B.coords.chart i x)) z.2) (Ico a b ×ˢ univ) :=
  A.chart_differential_continuous (B.coords.chart i) (B.smooth_chart i)
    (B.open_chart i) (B.smooth_inverse i)

/-- Material chart differentials are injective because each slice is an immersion. -/
public theorem chart_position_fderiv_injective_on [MeasurableSpace P]
    (B : Huisken1990.SmoothMaterialCover n P) {t : ℝ} (ht : t ∈ Ico a b)
    (i : Fin B.count) (x : X(n)) :
    Injective (fderiv ℝ ((fun p ↦ A.position (t,p)) ∘ B.coords.chart i) x) := by
  let c := B.coords.chart i
  let T := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  obtain ⟨u, hl, hu⟩ := B.smooth_inverse i
  have hc := B.smooth_chart i
  have ho := B.open_chart i
  have hcomp := mfderiv_comp x
    ((hu.contMDiffAt (ho.isOpen_range.mem_nhds (mem_range_self x))).mdifferentiableAt (by simp))
    (hc.contMDiffAt.mdifferentiableAt (by simp))
  have hid : u ∘ c = id := funext hl
  have hci : Injective (mfderiv D(n) I(n) c x) := by
    intro v w he
    have h' := congrArg (mfderiv I(n) D(n) u (c x)) he
    change (mfderiv I(n) D(n) u (c x)).comp (mfderiv D(n) I(n) c x) v =
      (mfderiv I(n) D(n) u (c x)).comp (mfderiv D(n) I(n) c x) w at h'
    rw [← hcomp] at h'
    simp only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h'
    have eq := (NormedSpace.fromTangentSpace ((u ∘ c) x)).symm.injective h'
    rw [hid, fderiv_id] at eq
    exact (NormedSpace.fromTangentSpace x).injective eq
  have hs : ContMDiff I(n) I(n+1) ∞ (fun p ↦ A.position (t,p)) :=
    (A.immersion_on ht).contMDiff
  have h := mfderiv_comp x (hs.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) x)
  intro v w he
  apply T.symm.injective
  apply hci
  apply (A.immersion_on ht).mfderiv_injective (by simp) _
  have he' := congrArg ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (A.position (t,c x))).symm) he
  rw [mfderiv_eq_fderiv] at h
  have hv := DFunLike.congr_fun h (T.symm v)
  have hw := DFunLike.congr_fun h (T.symm w)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, T] at hv hw
  exact hv.symm.trans (he'.trans hw)

/-- The coordinate tangent vectors of each material chart are independent. -/
public theorem chart_tangent_linearIndependent_on [MeasurableSpace P]
    (B : Huisken1990.SmoothMaterialCover n P) {t : ℝ} (ht : t ∈ Ico a b)
    (i : Fin B.count) (x : X(n)) :
    LinearIndependent ℝ (fun j : Fin n ↦
      fderiv ℝ ((fun p ↦ A.position (t,p)) ∘ B.coords.chart i) x (Pi.single j 1)) := by
  simpa [Pi.basisFun_apply, Function.comp_def] using
    (Pi.basisFun ℝ (Fin n)).linearIndependent.map'
      (fderiv ℝ ((fun p ↦ A.position (t,p)) ∘ B.coords.chart i) x).toLinearMap
      (LinearMap.ker_eq_bot.mpr (A.chart_position_fderiv_injective_on B ht i x))

end GeneralInitialFlow
end
end LeanGeometry.GMT.MeanCurvatureFlow
