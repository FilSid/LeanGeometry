module

public import LeanGeometry.Huisken1990.ClassicalFlow
public import LeanGeometry.Ilmanen1995.VectorFirstVariation
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Smooth immersed mean curvature flows

The evolving immersion has normal velocity equal to its trace mean curvature
vector. The equation is expressed in every smooth material chart. The material
velocity may have a tangential component and no global normal is chosen.
-/

namespace LeanGeometry.GMT.MeanCurvatureFlow

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

noncomputable section
local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "I(" n ")" => 𝓘(ℝ, V(n))
local notation "X(" n ")" => (Fin n → ℝ)
local notation "D(" n ")" => 𝓘(ℝ, Fin n → ℝ)

/-- A smooth immersed hypersurface flow with arbitrary material
parametrization. Its normal velocity equals the induced trace mean curvature
vector, with no global choice of unit normal. -/
public structure GeneralSmoothFlow (n : ℕ) (P : Type*) [TopologicalSpace P]
    [ChartedSpace V(n) P] [IsManifold I(n) ∞ P] (U : Set ℝ) where
  position : ℝ × P → V(n+1)
  smooth_position : ContMDiffOn (𝓘(ℝ, ℝ).prod I(n)) I(n+1) ∞ position (U ×ˢ univ)
  immersion : ∀ t ∈ U, Manifold.IsImmersion I(n) I(n+1) ∞ (fun p ↦ position (t,p))
  normal_velocity : ∀ t ∈ U, ∀ (c : X(n) → P), ContMDiff D(n) I(n) ∞ c →
    IsOpenEmbedding c →
    (∃ u : P → X(n), LeftInverse u c ∧ ContMDiffOn I(n) D(n) ∞ u (range c)) → ∀ x,
    let f := fun y ↦ position (t, c y)
    let e := fun i : Fin n ↦ Pi.single i (1 : ℝ)
    let L := Submodule.span ℝ (range fun i ↦ fderiv ℝ f x (e i))
    Lᗮ.starProjection (deriv (fun s ↦ position (s,c x)) t) =
      Ilmanen1995.chartMeanCurvatureVector f e x

namespace GeneralSmoothFlow

variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P]
  [IsManifold I(n) ∞ P] {U : Set ℝ}
  (A : GeneralSmoothFlow n P U)

/-- The moving induced Gram area, with immersed sheets counted with
multiplicity. -/
@[expose] public def inducedArea [CompactSpace P] [MeasurableSpace P] [BorelSpace P]
    (t : ℝ) : Measure P :=
  (Huisken1990.classicalMaterialCover n P).coords.inducedMeasure (fun p ↦ A.position (t,p))

/-- The source evolution equation in a material cover chart. -/
public theorem normal_velocity_chart [MeasurableSpace P] (B : Huisken1990.SmoothMaterialCover n P)
    {t : ℝ} (ht : t ∈ U) (i : Fin B.count) (x : X(n)) :
    let f := fun y ↦ A.position (t, B.coords.chart i y)
    let e := fun i : Fin n ↦ Pi.single i (1 : ℝ)
    let L := Submodule.span ℝ (range fun i ↦ fderiv ℝ f x (e i))
    Lᗮ.starProjection (deriv (fun s ↦ A.position (s,B.coords.chart i x)) t) =
      Ilmanen1995.chartMeanCurvatureVector f e x :=
  A.normal_velocity t ht (B.coords.chart i) (B.smooth_chart i) (B.open_chart i)
    (B.smooth_inverse i) x

/-- A fixed time slice is smooth in every material chart. -/
public theorem smooth_chart_position [MeasurableSpace P]
    (B : Huisken1990.SmoothMaterialCover n P) (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (i : Fin B.count) :
    ContDiff ℝ ∞ ((fun p ↦ A.position (t,p)) ∘ B.coords.chart i) := by
  have hs : ContMDiff I(n) I(n+1) ∞ (fun p ↦ A.position (t,p)) := by
    intro p
    exact (A.smooth_position.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht,trivial⟩)).comp
      p (contMDiffAt_const.prodMk contMDiffAt_id)
  exact (hs.comp (B.smooth_chart i)).contDiff

/-- The time-dependent immersion is smooth in a material chart near every
interior time. -/
public theorem smooth_material_position [MeasurableSpace P]
    (B : Huisken1990.SmoothMaterialCover n P) (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (i : Fin B.count) (x : X(n)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × X(n) ↦ A.position (z.1,B.coords.chart i z.2)) (t,x) := by
  have h := (A.smooth_position.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht,trivial⟩)).comp
    (t,x) ((contMDiff_id.prodMap (B.smooth_chart i)).contMDiffAt)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact contMDiffAt_iff_contDiffAt.mp h

/-- Material chart differentials are injective because each slice is an immersion. -/
public theorem chart_position_fderiv_injective [MeasurableSpace P]
    (B : Huisken1990.SmoothMaterialCover n P) (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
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
  have hs : ContMDiff I(n) I(n+1) ∞ (fun p ↦ A.position (t,p)) := by
    intro p
    exact (A.smooth_position.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht,trivial⟩)).comp
      p (contMDiffAt_const.prodMk contMDiffAt_id)
  have h := mfderiv_comp x (hs.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) x)
  intro v w he
  apply T.symm.injective
  apply hci
  apply (A.immersion t ht).mfderiv_injective (by simp) _
  have he' := congrArg ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (A.position (t,c x))).symm) he
  rw [mfderiv_eq_fderiv] at h
  have hv := DFunLike.congr_fun h (T.symm v)
  have hw := DFunLike.congr_fun h (T.symm w)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, T] at hv hw
  exact hv.symm.trans (he'.trans hw)

/-- The coordinate tangent vectors of each material chart are independent. -/
public theorem chart_tangent_linearIndependent [MeasurableSpace P]
    (B : Huisken1990.SmoothMaterialCover n P) (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (i : Fin B.count) (x : X(n)) :
    LinearIndependent ℝ (fun j : Fin n ↦
      fderiv ℝ ((fun p ↦ A.position (t,p)) ∘ B.coords.chart i) x (Pi.single j 1)) := by
  simpa [Pi.basisFun_apply, Function.comp_def] using
    (Pi.basisFun ℝ (Fin n)).linearIndependent.map'
      (fderiv ℝ ((fun p ↦ A.position (t,p)) ∘ B.coords.chart i) x).toLinearMap
      (LinearMap.ker_eq_bot.mpr (A.chart_position_fderiv_injective B hU ht i x))

/-- In a chart, material velocity is the time component of the differential. -/
public theorem material_velocity_eq [MeasurableSpace P] (B : Huisken1990.SmoothMaterialCover n P)
    (hU : IsOpen U) {t : ℝ} (ht : t ∈ U) (i : Fin B.count) (x : X(n)) :
    deriv (fun s ↦ A.position (s,B.coords.chart i x)) t =
      fderiv ℝ (fun z : ℝ × X(n) ↦ A.position (z.1,B.coords.chart i z.2)) (t,x) (1,0) := by
  have h := (A.smooth_material_position B hU ht i x).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ ↦ (s,x)) (1,0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (h.hasFDerivAt.comp_hasDerivAt t hline).deriv

/-- At a regular time the material velocity is C¹ in every material chart. -/
public theorem smooth_chart_velocity [MeasurableSpace P] (B : Huisken1990.SmoothMaterialCover n P)
    (hU : IsOpen U) {t : ℝ} (ht : t ∈ U) (i : Fin B.count) :
    ContDiff ℝ 1 (fun x ↦ deriv (fun s ↦ A.position (s,B.coords.chart i x)) t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h := (A.smooth_material_position B hU ht i x).fderiv_right (m := 1) (by simp)
  have h' : ContDiffAt ℝ 1 (fun y : X(n) ↦ fderiv ℝ
      (fun z : ℝ × X(n) ↦ A.position (z.1,B.coords.chart i z.2)) (t,y) (1,0)) x :=
    (h.clm_apply (contDiffAt_const (c := ((1,0) : ℝ × X(n))))).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  have heq : (fun y ↦ deriv (fun s ↦ A.position (s,B.coords.chart i y)) t) =
      (fun y ↦ fderiv ℝ (fun z : ℝ × X(n) ↦ A.position (z.1,B.coords.chart i z.2)) (t,y) (1,0)) :=
    funext (A.material_velocity_eq B hU ht i)
  rw [heq]
  exact h'

/-- At a regular time the material velocity is continuous on the manifold. -/
public theorem continuous_velocity [CompactSpace P] [MeasurableSpace P] [BorelSpace P]
    (hU : IsOpen U) {t : ℝ} (ht : t ∈ U) :
    Continuous (fun p ↦ deriv (fun s ↦ A.position (s,p)) t) := by
  let B := Huisken1990.classicalMaterialCover n P
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨i,x,rfl⟩ := B.coords.cover p
  apply (B.open_chart i).continuousAt_iff.mp
  exact (A.smooth_chart_velocity B hU ht i).continuous.continuousAt

end GeneralSmoothFlow
end
end LeanGeometry.GMT.MeanCurvatureFlow
