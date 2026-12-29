/-
Copyright (c) 2026 The DifferentialGeometry contributors.
Adapted from differential-geometry v1.0.0 by Yuan Liao, Ziyang Qin, Jui-Hui Chung,
Ayush Khaitan, Zhengyang Zhang, Hongzhou Lin, Zijian Zhang, Ligeng Zhu, Peng Lu,
Bennett Chow, and contributors, as credited in its CITATION.cff.
Revision 260d78bde1734eea2c25ed8b015c254d680f481f.
https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f
Original files:
  DifferentialGeometry/Geometry/Comparison/Hessian/AlongGeodesic.lean
  DifferentialGeometry/Geometry/Connection/ChartBridge/Scalar/Laplacian.lean
  DifferentialGeometry/Geometry/Comparison/Laplacian/Radial.lean
Released under the Apache License 2.0. See external/differential-geometry/LICENSE
and external/differential-geometry/NOTICE for the original license and attribution.
Modifications: retain the Hessian along geodesics, its trace identity, and the Laplacian
of an exponential branch. Use the local radial trace decomposition.
-/
module

public import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Shape
public import DifferentialGeometry.Geometry.Exponential.Variation.BranchHessian
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import LeanGeometry.Bridges.Kahler.ShrinkerDistanceSupportTrace
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Connection.Hessian.Scalar
import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
import DifferentialGeometry.Geometry.Operator.Hessian.Realization

/-! # Hessian and Laplacian of an exponential branch

The radial Hessian term vanishes. The remaining trace is the Jacobi mean
curvature divided by the speed of the radial geodesic.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.TensorField
open scoped ContDiff Manifold Matrix Topology

namespace LeanGeometry.Riemannian

section AlongGeodesic

open DifferentialGeometry.Geometry.Geodesic.Equation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem deriv_comp_eq_inner_grad_velocity
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (t : ℝ) :
    deriv (f ∘ γ) t =
      g.inner (γ t) (gradFun (I := I) g f (γ t))
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1) := by
  have hfmd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t) :=
    hf.contMDiffAt.mdifferentiableAt (by simp)
  have hγmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    hγ.contMDiffAt.mdifferentiableAt (by simp)
  let e : TangentSpace 𝓘(ℝ, ℝ) t :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1
  have he : e = (1 : TangentSpace 𝓘(ℝ, ℝ) t) := by
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).injective
    simp only [e, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hd : deriv (f ∘ γ) t = mvfderiv 𝓘(ℝ, ℝ) (f ∘ γ) t e := by
    unfold mvfderiv
    rw [mfderiv_eq_fderiv]
    change deriv (f ∘ γ) t =
      fderiv ℝ (f ∘ γ) t (NormedSpace.fromTangentSpace (𝕜 := ℝ) t e)
    rw [show NormedSpace.fromTangentSpace (𝕜 := ℝ) t e = 1 by
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).apply_symm_apply 1,
      fderiv_apply_one_eq_deriv]
  rw [hd, mvfderiv_comp_apply t hfmd hγmd e, he]
  exact (inner_gradFun (I := I) g f (γ t)
    ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1)).symm

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem deriv2_comp_geo_at
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {t : ℝ} (hgeo : HasGeodesicEquationAt (I := I) g γ t) :
    (deriv^[2] (f ∘ γ)) t =
      hessFun (I := I) g f (γ t)
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1)
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1) := by
  rw [hessFun_eq_abstract g hf]
  have h1 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1 =
      (1 : TangentSpace 𝓘(ℝ, ℝ) t) := by
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  simpa only [iteratedDeriv_eq_iterate, h1] using
    (abstractHessian_apply_velocity_of_hasGeodesicEquationAt g
    (hf.contMDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (hγ.contMDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (BoundarylessManifold.isInteriorPoint (I := I)) hgeo).symm

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem deriv2_comp_geo
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hgeo : IsGeodesic (I := I) g γ) (t : ℝ) :
    (deriv^[2] (f ∘ γ)) t =
      hessFun (I := I) g f (γ t)
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1)
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1) :=
  deriv2_comp_geo_at (I := I) g hf hγ (hgeo t)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem deriv2_geo_on_at
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {t : ℝ} (hgeo : HasGeodesicEquationAt (I := I) g γ t)
    (ht : γ t ∈ U) :
    (deriv^[2] (f ∘ γ)) t =
      hessFun (I := I) g f (γ t)
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1)
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1) := by
  obtain ⟨F, hF, hFf⟩ := DifferentialGeometry.exists_smooth_germ (I := I) hU ht hf
  have hcomp : (F ∘ γ) =ᶠ[𝓝 t] (f ∘ γ) :=
    hγ.continuous.continuousAt.eventually hFf
  calc
    (deriv^[2] (f ∘ γ)) t = (deriv^[2] (F ∘ γ)) t := by
      exact Filter.EventuallyEq.deriv_eq hcomp.symm.deriv
    _ = hessFun (I := I) g F (γ t)
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1)
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1) :=
      deriv2_comp_geo_at (I := I) g hF hγ hgeo
    _ = hessFun (I := I) g f (γ t)
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1)
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1) := by
      rw [hessFun_congr (I := I) g hFf]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem deriv2_comp_geo_on
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hgeo : IsGeodesic (I := I) g γ) {t : ℝ} (ht : γ t ∈ U) :
    (deriv^[2] (f ∘ γ)) t =
      hessFun (I := I) g f (γ t)
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1)
        ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1) :=
  deriv2_geo_on_at (I := I) g hU hf hγ (hgeo t) ht


end AlongGeodesic

section LaplacianTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Geometry.TensorField.Coordinates

noncomputable def hessTensorAt
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    TensorField.Tensor0SSpace (E := E) (H := H) (I := I) (M := M) 2 x := by
  let _ : T2Space (TangentSpace I x) := inferInstanceAs (T2Space E)
  exact
    (((continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).symm.toContinuousLinearMap).comp
      (hessFun (I := I) g f x).toContinuousBilinearMap).uncurryLeft

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] in
@[simp]
theorem hessTensorAt_apply
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M)
    (v w : TangentSpace I x) :
    hessTensorAt (I := I) g f x (vec2 (I := I) v w) =
      hessFun (I := I) g f x v w := by
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma hessianSec_leviCivita_eq_hessTensorAt
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    hessianSec (I := I) (leviCivitaConnection (I := I) g)
      (leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g)
      f hf x = hessTensorAt (I := I) g f x := by
  classical
  let hcov : (leviCivitaConnection (I := I) g).ContMDiffCovariantDerivativeLocally
      (∞ : WithTop ℕ∞) :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  change hessianSec (I := I) (leviCivitaConnection (I := I) g) hcov f hf x =
    hessTensorAt (I := I) g f x
  let basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    Module.finBasis ℝ (TangentSpace I x)
  apply ext0S_basis (I := I) basis
  intro slots
  have hslots : (fun a : Fin 2 => basis (slots a)) =
      vec2 (I := I) (basis (slots 0)) (basis (slots 1)) := by
    funext a
    fin_cases a <;> rfl
  simp only [component0S_apply, hslots, hessTensorAt_apply]
  rw [hessSec_inner_cov (I := I) (leviCivitaConnection (I := I) g) hcov g
    (leviCivitaConnection_isMetricCompatible (I := I) g) f hf x]
  exact (hessFun_eq_cov_grad (I := I) g hf x
    (basis (slots 0)) (basis (slots 1))).symm

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem lap_eq_hess_on [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {U : Set M} {x : M}
    (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hx : x ∈ U) :
    laplacian (I := I) (leviCivitaConnection (I := I) g) g f x =
      metricTracePair0SAt (I := I) g (hessTensorAt (I := I) g f x) := by
  obtain ⟨F, hF, hFf⟩ :=
    DifferentialGeometry.exists_smooth_germ (I := I) hU hx hf
  have hlap :
      laplacian (I := I) (leviCivitaConnection (I := I) g) g f x =
        laplacian (I := I) (leviCivitaConnection (I := I) g) g F x :=
    laplacian_congr_of_eventuallyEq (I := I) (leviCivitaConnection (I := I) g) g
      (hf.contMDiffAt (hU.mem_nhds hx)) hF.contMDiffAt hFf.symm
  rw [hlap]
  rw [laplacian_eq_metricTrace_hessian (I := I)
    (leviCivitaConnection (I := I) g)
    (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) (M := M) g)
    g (leviCivitaConnection_isMetricCompatible (I := I) g) hF x]
  rw [hessianSec_leviCivita_eq_hessTensorAt (I := I) g hF x]
  have hH : hessTensorAt (I := I) g F x = hessTensorAt (I := I) g f x := by
    unfold hessTensorAt
    rw [hessFun_congr (I := I) g hFf]
  rw [hH]

end LaplacianTrace

section Radial

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem branchDeriv2_zero
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w))}
    {p : M}
    (B : Inverse.Branch.ExponentialInverseBranch (I := I) g hEnorm p)
    {x : TangentSpace I p} {t : Real}
    (ht : 0 < t)
    (hsrc : t • (x : E) ∈ B.hom.source) :
    (deriv^[2]
      (fun s : Real =>
        Inverse.branchRadius (I := I) g B
          (intrinsicGeodesic (I := I) g hEnorm p x s))) t = 0 := by
  let f : Real → Real := fun s =>
    Inverse.branchRadius (I := I) g B
      (intrinsicGeodesic (I := I) g hEnorm p x s)
  let a : Real := Real.sqrt (g.inner p x x)
  let ℓ : Real → Real := fun s => s * a
  have hray : f =ᶠ[𝓝 t] ℓ := by
    simpa only [f, ℓ, a] using
      Inverse.branchRadius_ray (I := I) B ht hsrc
  calc
    (deriv^[2] f) t = (deriv^[2] ℓ) t :=
      Filter.EventuallyEq.deriv_eq hray.deriv
    _ = 0 := by
      change deriv (deriv ℓ) t = 0
      have hfirst : deriv ℓ = fun _ : Real => a := by
        funext s
        simpa only [ℓ, id_eq, one_mul] using
          ((hasDerivAt_id s).mul_const a).deriv
      rw [hfirst, deriv_const]

theorem branchHess_radial
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w))}
    {p : M}
    (B : Inverse.Branch.ExponentialInverseBranch (I := I) g hEnorm p)
    {u : TangentSpace I p}
    (hu : (u : E) ∈ B.hom.source)
    (hu_pos : 0 < g.inner p u u) :
    let γ : Real → M :=
      intrinsicGeodesic (I := I) g hEnorm p u
    hessFun (I := I) g
        (Inverse.branchRadius (I := I) g B)
        (γ 1) (ParallelTransport.curveVelocity (I := I) γ 1)
        (ParallelTransport.curveVelocity (I := I) γ 1) = 0 := by
  dsimp only
  let γ : Real → M :=
    intrinsicGeodesic (I := I) g hEnorm p u
  obtain ⟨U, hUopen, hqU, hrU⟩ :=
    Inverse.branchRadius_open (I := I) B hu hu_pos
  have hγ : ContMDiff 𝓘(Real, Real) I ∞ γ := by
    apply contMDiffOn_univ.mp
    refine Geodesic.Chart.isGeodesicOn_contMDiffOn_infty
      (I := I) g isOpen_univ ?_ ?_
    · exact
        (intrinsicGeodesic_isGeodesic (I := I) g hEnorm p u).isGeodesicOn
          Set.univ
    · exact
        (intrinsicGeodesic_continuous (I := I) g hEnorm p u).continuousOn
  have hgeo : Geodesic.Equation.IsGeodesic (I := I) g γ := by
    simpa only [γ] using
      intrinsicGeodesic_isGeodesic (I := I) g hEnorm p u
  have hqU' : γ 1 ∈ U := by
    convert hqU using 1
    rfl
  have htrace :=
    deriv2_comp_geo_on (I := I) g hUopen hrU hγ hgeo hqU'
  have hu1 :
      (1 : Real) • (u : E) ∈ B.hom.source := by
    simpa only [one_smul] using hu
  have hzero :
      (deriv^[2]
        (Inverse.branchRadius (I := I) g B ∘ γ)) 1 = 0 := by
    have hfun :
        Inverse.branchRadius (I := I) g B ∘ γ =
          fun s ↦ Inverse.branchRadius (I := I) g B
            (intrinsicGeodesic (I := I) g hEnorm p u s) := by
      funext s
      rfl
    rw [hfun]
    exact branchDeriv2_zero (I := I) B (t := (1 : Real)) zero_lt_one hu1
  rw [htrace] at hzero
  convert hzero using 1
  rfl

theorem branchLap_eq_mean
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {p : M}
    (B : Inverse.Branch.ExponentialInverseBranch (I := I) g hEnorm p)
    (u : TangentSpace I p)
    (v : ι → TangentSpace I p)
    (hu : (u : E) ∈ B.hom.source)
    (hu_pos : 0 < g.inner p u u)
    (hv : LinearIndependent Real v)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hcard :
      Fintype.card ι = Module.finrank Real E - 1) :
    let γ : Real → M :=
      intrinsicGeodesic (I := I) g hEnorm p u
    let V := fun i =>
      Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
    laplacian (I := I) (leviCivitaConnection (I := I) g) g
        (Inverse.branchRadius (I := I) g B) (γ 1)
      =
        curveMean (I := I) g γ V 1 /
          Real.sqrt (g.inner p u u) := by
  classical
  dsimp only
  let γ : Real → M :=
    intrinsicGeodesic (I := I) g hEnorm p u
  let V := fun i =>
    Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
  let q : M := γ 1
  let Z : TangentSpace I q := ParallelTransport.curveVelocity (I := I) γ 1
  let Hess :
      Tensor0SSpace
        (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 2 q :=
    hessTensorAt (I := I) g (Inverse.branchRadius (I := I) g B) q
  obtain ⟨U, hUopen, hqU, hrU⟩ :=
    Inverse.branchRadius_open (I := I) B hu hu_pos
  have hqU' : q ∈ U := by
    convert hqU using 1
    rfl
  have hZ : 0 < g.inner q Z Z := by
    rw [show g.inner q Z Z = g.inner p u u by
      convert intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u 1 using 1
      rfl]
    exact hu_pos
  have hperp_end : ∀ i, g.inner q Z (V i 1) = 0 := by
    intro i
    have hp :
        g.inner q Z (V i 1) = g.inner p u (v i) := by
      convert Variation.intrinsicJacobi_perp (I := I) g hEnorm p u (v i) using 1
      rfl
    exact hp.trans (hperp i)
  have hLI : LinearIndependent Real fun i => V i 1 := by
    simpa only [V] using Variation.intrinsicJacobi_li (I := I) B hu v hv
  have hsplit :=
    trace_eq_line_add (I := I) g Z (fun i => V i 1) Hess
      hZ hperp_end hLI hcard
  have hradial : Hess (vec2 (I := I) Z Z) = 0 := by
    rw [hessTensorAt_apply]
    simpa only [q, Z, γ] using
      branchHess_radial (I := I) B hu hu_pos
  let G : Matrix ι ι Real :=
    Matrix.of fun i j => g.inner q (V i 1) (V j 1)
  let A : Matrix ι ι Real :=
    Matrix.of fun i j => Hess (vec2 (I := I) (V i 1) (V j 1))
  have hA :
      A =
        (Real.sqrt (g.inner p u u))⁻¹ •
          curveMixedGram (I := I) g γ V 1 := by
    ext i j
    simp only [A, Hess, Matrix.smul_apply, curveMixedGram, Matrix.of_apply,
      hessTensorAt_apply]
    rw [Variation.branchHess_shape (I := I) B hu hu_pos (hperp i) (hperp j)]
    simp only [γ, V, smul_eq_mul]
    rw [div_eq_mul_inv, mul_comm]
  have hmean :
      Matrix.trace (G⁻¹ * A) =
        curveMean (I := I) g γ V 1 /
          Real.sqrt (g.inner p u u) := by
    rw [hA, Matrix.mul_smul, Matrix.trace_smul]
    simp only [smul_eq_mul, curveMean, curveShape, div_eq_mul_inv]
    change
      (Real.sqrt (g.inner p u u))⁻¹ *
          Matrix.trace
            ((curveGram (I := I) g γ V 1)⁻¹ *
              curveMixedGram (I := I) g γ V 1) =
        Matrix.trace
            ((curveGram (I := I) g γ V 1)⁻¹ *
              curveMixedGram (I := I) g γ V 1) *
          (Real.sqrt (g.inner p u u))⁻¹
    ring
  have hlap :=
    lap_eq_hess_on (I := I) g hUopen hrU hqU'
  rw [hlap]
  change metricTracePair0SAt (I := I) g Hess = _
  simpa only [G, A, hradial, mul_zero, zero_add, hmean] using hsplit

end Radial

end LeanGeometry.Riemannian
