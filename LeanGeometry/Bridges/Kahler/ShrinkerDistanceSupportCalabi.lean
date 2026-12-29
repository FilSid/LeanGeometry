/-
Copyright (c) 2026 The DifferentialGeometry contributors.
Adapted from differential-geometry v1.0.0 by Yuan Liao, Ziyang Qin, Jui-Hui Chung,
Ayush Khaitan, Zhengyang Zhang, Hongzhou Lin, Zijian Zhang, Ligeng Zhu, Peng Lu,
Bennett Chow, and contributors, as credited in its CITATION.cff.
Revision 260d78bde1734eea2c25ed8b015c254d680f481f.
https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f
Original files:
  DifferentialGeometry/Geometry/Comparison/Distance/Calabi.lean
  DifferentialGeometry/Geometry/Comparison/Volume/RadialComparison.lean
Released under the Apache License 2.0. See external/differential-geometry/LICENSE
and external/differential-geometry/NOTICE for the original license and attribution.
Modifications: use one terminal-segment structure with nonconjugacy on its positive
parameter interval. Extract the exponential upper support and Jacobi frame
calculation, with no diagonal exponential or volume comparison imports.
-/
module

public import LeanGeometry.Bridges.Kahler.ShrinkerDistanceSupportHessian
public import DifferentialGeometry.Geometry.Exponential.Inverse.Radius
import LeanGeometry.Bridges.Kahler.ShrinkerDistanceSupportGeodesic
import all DifferentialGeometry.Geometry.Exponential.Inverse.Radius

/-! # Calabi upper supports of distance

The local inverse of the exponential of the shortened geodesic gives an upper
support by the triangle inequality. Its gradient is the unit terminal velocity.
-/

public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped Manifold ContDiff ENNReal

namespace LeanGeometry.Riemannian

open DifferentialGeometry DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Exponential.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
/-- A positive-length terminal subsegment of a minimizing geodesic. Its
initial point is strictly inside the full segment, so the terminal exponential
vector is nonconjugate even when the original endpoint lies in the cut locus. -/
structure CalabiTail
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (O x : M) (r : Real) where
  splitPoint : M
  endpointVector : TangentSpace I splitPoint
  initialLength : Real
  terminalLength : Real
  branch : DifferentialGeometry.Geometry.Exponential.Inverse.Branch.ExponentialInverseBranch (I := I) g hEnorm splitPoint
  initialLength_pos : 0 < initialLength
  initialLength_nonneg : 0 ≤ initialLength
  terminalLength_pos : 0 < terminalLength
  length_sum : initialLength + terminalLength = r
  initial_edist : riemannianEDist I O splitPoint = ENNReal.ofReal initialLength
  endpointVector_norm : Real.sqrt (g.inner splitPoint endpointVector endpointVector) = terminalLength
  source_mem : (endpointVector : E) ∈ branch.hom.source
  map_eq : branch.hom (endpointVector : E) = x
  no_conjugate : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
    ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm splitPoint
      ((t • endpointVector : TangentSpace I splitPoint) : E)


attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem CalabiTail.exp_eq
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w))}
    {O x : M} {r : Real}
    (tail : CalabiTail (I := I) g hEnorm O x r) :
    expMapIntrinsic (I := I) g hEnorm tail.splitPoint tail.endpointVector = x :=
  (tail.branch.hom_eq tail.source_mem).trans tail.map_eq

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
/-- Shorten a minimizing radial geodesic at an interior parameter. -/
theorem exists_calabiTail_of_minimizing_vector
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {O x : M} {r : Real} (v : TangentSpace I O)
    (hexp : expMapIntrinsic (I := I) g hEnorm O v = x)
    (hlen : Real.sqrt (g.inner O v v) = r)
    (hr : 0 < r)
    (hr_def : r = (riemannianEDist I O x).toReal)
    (s₀ : Real) (hs₀ : s₀ ∈ Set.Ioo (0 : Real) 1) :
    ∃ tail : CalabiTail (I := I) g hEnorm O x r,
      tail.initialLength = s₀ * r ∧ tail.terminalLength = (1 - s₀) * r := by
  classical
  let z : TangentBundle I M :=
    DifferentialGeometry.Geometry.Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm O v s₀
  let u : TangentSpace I z.proj := (1 - s₀) • z.snd
  let zE : E := tangentSpaceModelContinuousLinearEquiv (I := I) z.proj z.snd
  let uE : E := (1 - s₀) • zE
  have huE :
      uE = tangentSpaceModelContinuousLinearEquiv (I := I) z.proj u := by
    dsimp only [uE, zE, u]
    rw [map_smul]
  let left : Real := s₀ * r
  let ell : Real := (1 - s₀) * r
  have hs₀_closed : s₀ ∈ Set.Icc (0 : Real) 1 :=
    ⟨hs₀.1.le, hs₀.2.le⟩
  have hfin : riemannianEDist I O x ≠ (⊤ : ENNReal) := by
    intro htop
    rw [htop, ENNReal.toReal_top] at hr_def
    linarith
  have hlen_dist :
      Real.sqrt (g.inner O v v) =
        (riemannianEDist I O x).toReal :=
    hlen.trans hr_def
  have hnot :
      ¬ DifferentialGeometry.Geometry.ConjugatePoint.IsConjVec (I := I) g hEnorm z.proj
        (tangentSpaceModelContinuousLinearEquiv (I := I) z.proj u) := by
    with_unfolding_all
      exact tail_not_conj_of_min
        (I := I) g hEnorm v hexp hlen_dist (hr_def ▸ hr) hs₀
  obtain ⟨B, hsource⟩ :=
    DifferentialGeometry.Geometry.Exponential.Inverse.branch_of_not_conj (I := I) g hEnorm hnot
  have hexp_tail :
      expMapIntrinsic (I := I) g hEnorm z.proj u = x := by
    have hcontinue :=
      congrFun
        (DifferentialGeometry.Geometry.Exponential.intrinsicGeodesic_continuation
          (I := I) g hEnorm O v s₀) (1 - s₀)
    have hend :
        intrinsicGeodesic (I := I) g hEnorm O v 1 = x := by
      simpa only [expMapIntrinsic_def] using hexp
    change intrinsicGeodesic (I := I) g hEnorm z.proj u 1 = x
    dsimp only [u]
    rw [intrinsicGeodesic_smul (I := I) g hEnorm]
    rw [show z.proj =
        intrinsicGeodesic (I := I) g hEnorm O v s₀ by
          exact DifferentialGeometry.Geometry.Exponential.Intrinsic.velocityLift_proj
            (I := I) g hEnorm O v s₀]
    rw [show z.snd =
        (mfderiv 𝓘(Real, Real) I
          (intrinsicGeodesic (I := I) g hEnorm O v) s₀ :
            Real →L[Real] TangentSpace I
              (intrinsicGeodesic (I := I) g hEnorm O v s₀)) 1 by rfl]
    calc
      intrinsicGeodesic (I := I) g hEnorm
          (intrinsicGeodesic (I := I) g hEnorm O v s₀)
          (mfderiv 𝓘(Real, Real) I
            (intrinsicGeodesic (I := I) g hEnorm O v) s₀ 1)
          (1 - s₀) =
          intrinsicGeodesic (I := I) g hEnorm O v (1 - s₀ + s₀) :=
        hcontinue.symm
      _ = intrinsicGeodesic (I := I) g hEnorm O v 1 := by
        congr 1
        ring
      _ = x := hend
  have hmap_eq : B.hom uE = x :=
    by
      rw [huE]
      exact (B.hom_eq hsource).symm.trans hexp_tail
  have htail_no :
      ∀ t ∈ Set.Ioc (0 : Real) 1,
        ¬ DifferentialGeometry.Geometry.ConjugatePoint.IsConjVec (I := I) g hEnorm z.proj
          (t • uE) := by
    intro t ht
    have htModel :
        t • uE = tangentSpaceModelContinuousLinearEquiv (I := I) z.proj (t • u) := by
      dsimp only [uE, zE, u]
      rw [map_smul, map_smul]
    rw [htModel]
    with_unfolding_all
      exact tail_no_conj
        (I := I) g hEnorm v hexp hlen_dist (hr_def ▸ hr) hs₀ t ht
  have hspeed :
      g.inner z.proj z.snd z.snd = g.inner O v v := by
    rw [show z.proj = intrinsicGeodesic (I := I) g hEnorm O v s₀ by
      exact DifferentialGeometry.Geometry.Exponential.Intrinsic.velocityLift_proj
        (I := I) g hEnorm O v s₀]
    rw [show z.snd =
        (mfderiv 𝓘(Real, Real) I
          (intrinsicGeodesic (I := I) g hEnorm O v) s₀ :
            Real →L[Real] TangentSpace I
              (intrinsicGeodesic (I := I) g hEnorm O v s₀)) 1 by rfl]
    exact DifferentialGeometry.Geometry.Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm O v s₀
  have hu_norm :
      Real.sqrt (g.inner z.proj u u) = ell := by
    dsimp only [u]
    rw [DifferentialGeometry.Geometry.Exponential.sqrt_gInner_smul_self (I := I) g z.proj
      (sub_nonneg.mpr hs₀.2.le) z.snd, hspeed, hlen]
  have hleft :
      riemannianEDist I O z.proj = ENNReal.ofReal left := by
    simpa only [z, DifferentialGeometry.Geometry.Exponential.Intrinsic.velocityLift_proj, left] using
      minSegment_edist
        (I := I) g hEnorm v hexp hlen hr_def hfin hs₀_closed
  have hleftPos : 0 < left := by
    exact mul_pos hs₀.1 hr
  refine ⟨{
    splitPoint := z.proj
    endpointVector := u
    initialLength := left
    terminalLength := ell
    branch := B
    initialLength_pos := hleftPos
    initialLength_nonneg := hleftPos.le
    terminalLength_pos := by
      exact mul_pos (sub_pos.mpr hs₀.2) hr
    length_sum := by
      dsimp [left, ell]
      ring
    initial_edist := hleft
    endpointVector_norm := hu_norm
    source_mem := hsource
    map_eq := hmap_eq
    no_conjugate := htail_no
  }, rfl, rfl⟩

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem CalabiTail.calabi_support_of_frame
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {O x : M} {r : Real}
    (S : CalabiTail (I := I) g hEnorm O x r)
    (w : Fin (Module.finrank Real E - 1) → TangentSpace I S.splitPoint)
    (hwLI : LinearIndependent Real w)
    (hwperp : ∀ i, g.inner S.splitPoint S.endpointVector (w i) = 0) :
    let rho : M → Real := fun y =>
      S.initialLength + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius
        (I := I) g S.branch y
    ContMDiffAt I 𝓘(Real, Real) ∞ rho x ∧
    rho x = r ∧
    (∀ᶠ y in 𝓝 x, (riemannianEDist I O y).toReal ≤ rho y) ∧
    (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(Real, Real) rho y) ∧
    MDifferentiableAt I (I.prod 𝓘(Real, E))
      (T% fun y : M => gradientFun (I := I) g rho y) x ∧
    g.inner x
        (gradientFun (I := I) g rho x)
        (gradientFun (I := I) g rho x) = 1 ∧
    laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x =
      DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.curveMean (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm S.splitPoint S.endpointVector)
          (fun i => DifferentialGeometry.Geometry.Exponential.Variation.intrinsicJacobi (I := I) g hEnorm S.splitPoint S.endpointVector (w i)) 1 /
        S.terminalLength := by
  classical
  dsimp only
  have hexp : expMapIntrinsic (I := I) g hEnorm S.splitPoint S.endpointVector = x :=
    (S.branch.hom_eq S.source_mem).trans S.map_eq
  have htarget : x ∈ S.branch.dom := by
    have hmem : S.branch.hom (S.endpointVector : E) ∈ S.branch.hom.target :=
      S.branch.hom.map_source S.source_mem
    rw [S.map_eq] at hmem
    exact hmem
  have hsqrt_pos :
      0 < Real.sqrt (g.inner S.splitPoint S.endpointVector S.endpointVector) := by
    rw [S.endpointVector_norm]
    exact S.terminalLength_pos
  have hu_pos : 0 < g.inner S.splitPoint S.endpointVector S.endpointVector :=
    Real.sqrt_pos.mp hsqrt_pos
  let rho : M → Real := fun y =>
    S.initialLength + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch y
  have hbr_inf :
      ContMDiffAt I 𝓘(Real, Real) ∞
        (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) x := by
    have h :=
      DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius_infAt (I := I) S.branch S.source_mem hu_pos
    rw [hexp] at h
    exact h
  have hrho_inf : ContMDiffAt I 𝓘(Real, Real) ∞ rho x := by
    exact contMDiffAt_const.add hbr_inf
  have hrad_x :
      DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch x = S.terminalLength := by
    calc
      DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch x =
          DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch
            (expMapIntrinsic (I := I) g hEnorm S.splitPoint S.endpointVector) :=
        congrArg (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) hexp.symm
      _ = Real.sqrt (g.inner S.splitPoint S.endpointVector S.endpointVector) :=
        DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius_exp (I := I) S.branch S.source_mem
      _ = S.terminalLength := S.endpointVector_norm
  have hrho_x : rho x = r := by
    dsimp only [rho]
    rw [hrad_x, S.length_sum]
  have hupper :
      ∀ᶠ y in 𝓝 x,
        (riemannianEDist I O y).toReal ≤ rho y := by
    filter_upwards [
      S.branch.hom.open_target.mem_nhds htarget] with y hy
    have hrad_nonneg :
        0 ≤ DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch y :=
      Real.sqrt_nonneg _
    have hdist :
        riemannianEDist I O y ≤
          ENNReal.ofReal S.initialLength +
            ENNReal.ofReal
              (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch y) := by
      calc
        riemannianEDist I O y ≤
            riemannianEDist I O S.splitPoint +
              riemannianEDist I S.splitPoint y :=
          Manifold.riemannianEDist_triangle
        _ ≤ ENNReal.ofReal S.initialLength +
              ENNReal.ofReal
                (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch y) := by
          exact add_le_add S.initial_edist.le
            (S.branch.edist_le_radius hy)
    have hreal :=
      ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr
          ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hdist
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal S.initialLength_nonneg,
      ENNReal.toReal_ofReal hrad_nonneg] at hreal
    exact hreal
  have hbr_diff :
      MDifferentiableAt I 𝓘(Real, Real)
        (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) x :=
    hbr_inf.mdifferentiableAt (by simp)
  have hgrad_rho :
      gradientFun (I := I) g rho x =
        gradientFun (I := I) g
          (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) x := by
    calc
      gradientFun (I := I) g rho x =
          gradientFun (I := I) g (fun _ : M => S.initialLength) x +
            gradientFun (I := I) g
              (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) x := by
        exact gradientFun_add (I := I) g
          mdifferentiableAt_const hbr_diff
      _ = gradientFun (I := I) g
            (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) x := by
        rw [gradientFun_const, zero_add]
  let velocityAtOne : TangentSpace I
      (intrinsicGeodesic (I := I) g hEnorm S.splitPoint S.endpointVector 1) :=
    (mfderiv 𝓘(Real, Real) I
      (intrinsicGeodesic (I := I) g hEnorm S.splitPoint S.endpointVector) 1) 1
  let velocityE : E :=
    tangentSpaceModelContinuousLinearEquiv (I := I)
      (intrinsicGeodesic (I := I) g hEnorm S.splitPoint S.endpointVector 1) velocityAtOne
  let Vx : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
      velocityE
  have hgrad_br :
      gradientFun (I := I) g
          (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) x =
        (Real.sqrt (g.inner S.splitPoint S.endpointVector S.endpointVector))⁻¹ •
          Vx := by
    have h :=
      DifferentialGeometry.Geometry.Exponential.Inverse.grad_branchRadius
        (I := I) S.branch S.source_mem hu_pos
    rw [hexp] at h
    dsimp only [Vx, velocityE, velocityAtOne]
    with_unfolding_all
      exact h
  have hspeed :
      g.inner x Vx Vx =
        g.inner S.splitPoint S.endpointVector S.endpointVector := by
    have h :=
      DifferentialGeometry.Geometry.Exponential.intrinsicGeodesic_speedSq_eq
        (I := I) g hEnorm S.splitPoint S.endpointVector 1
    rw [← expMapIntrinsic_def, hexp] at h
    dsimp only [Vx, velocityE, velocityAtOne]
    exact h
  have hu_sq :
      g.inner S.splitPoint S.endpointVector S.endpointVector = S.terminalLength ^ 2 := by
    have hsq :=
      Real.sq_sqrt
        (metric_inner_self_nonneg (I := I) g S.splitPoint S.endpointVector)
    rw [S.endpointVector_norm] at hsq
    exact hsq.symm
  have hgrad_norm :
      g.inner x
          (gradientFun (I := I) g rho x)
          (gradientFun (I := I) g rho x) = 1 := by
    rw [hgrad_rho, hgrad_br,
      SmoothRiemannianMetric.metric_inner_smul_self (I := I) g x, hspeed, S.endpointVector_norm,
      hu_sq]
    field_simp [S.terminalLength_pos.ne']
  obtain ⟨U, hUopen, hxU, hbrU⟩ :=
    DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius_open
      (I := I) S.branch S.source_mem hu_pos
  rw [hexp] at hxU
  have hrhoU :
      ContMDiffOn I 𝓘(Real, Real) ∞ rho U := by
    dsimp only [rho]
    change ContMDiffOn I 𝓘(Real, Real) ∞
      ((fun _ : M => S.initialLength) + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) U
    exact contMDiffOn_const.add hbrU
  have hrho_ev :
      ∀ᶠ y in 𝓝 x,
        MDifferentiableAt I 𝓘(Real, Real) rho y := by
    filter_upwards [hUopen.mem_nhds hxU] with y hy
    exact
      ((hrhoU y hy).contMDiffAt
        (hUopen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hrho_grad :
      MDiffAt
        (T% fun y : M =>
          gradientFun (I := I) g rho y) x :=
    gradientFun_mdiffOn (I := I) g hUopen hrhoU hxU
  have hbr_ev :
      ∀ᶠ y in 𝓝 x,
        MDifferentiableAt I 𝓘(Real, Real)
          (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) y := by
    filter_upwards [hUopen.mem_nhds hxU] with y hy
    exact
      ((hbrU y hy).contMDiffAt
        (hUopen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hbr_grad :
      MDiffAt
        (T% fun y : M =>
          gradientFun (I := I) g
            (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) y) x :=
    gradientFun_mdiffOn (I := I) g hUopen hbrU hxU
  have hlap_rho :
      laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x =
        laplacian (I := I) (leviCivitaConnection (I := I) g) g
          (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) x := by
    exact laplacian_add_const
      (I := I) (leviCivitaConnection (I := I) g) g S.initialLength hbr_ev hbr_grad
  have hlap_br :=
    branchLap_eq_mean
      (I := I) g hEnorm S.branch S.endpointVector w
        S.source_mem hu_pos hwLI hwperp (by simp)
  dsimp only at hlap_br
  rw [← expMapIntrinsic_def, hexp, S.endpointVector_norm] at hlap_br
  refine ⟨hrho_inf, hrho_x, hupper, hrho_ev, hrho_grad,
    hgrad_norm, hlap_rho.trans hlap_br⟩

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem CalabiTail.inner_grad_support_eq_deriv
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm (I := I) (M := M) g}
    {O x : M} {r : Real}
    (tail : CalabiTail (I := I) g hEnorm O x r)
    (F : C^∞⟮I, M; Real⟯) :
    g.inner x (gradFun (I := I) g F x)
        (gradientFun (I := I) g
          (fun y => tail.initialLength + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch y) x) =
      deriv (F ∘ intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector) 1 /
        tail.terminalLength := by
  have hu_pos : 0 < g.inner tail.splitPoint tail.endpointVector tail.endpointVector := by
    apply Real.sqrt_pos.mp
    rw [tail.endpointVector_norm]
    exact tail.terminalLength_pos
  let rho : M → Real := fun y =>
    tail.initialLength + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch y
  have hbr_inf :
      ContMDiffAt I 𝓘(Real, Real) ∞
        (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch) x := by
    have h :=
      DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius_infAt (I := I) tail.branch tail.source_mem hu_pos
    rw [tail.exp_eq] at h
    exact h
  have hbr_diff :
      MDifferentiableAt I 𝓘(Real, Real)
        (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch) x :=
    hbr_inf.mdifferentiableAt (by simp)
  have hgrad_rho :
      gradientFun (I := I) g rho x =
        gradientFun (I := I) g
          (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch) x := by
    calc
      gradientFun (I := I) g rho x =
          gradientFun (I := I) g (fun _ : M => tail.initialLength) x +
            gradientFun (I := I) g
              (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch) x := by
        exact gradientFun_add (I := I) g
          mdifferentiableAt_const hbr_diff
      _ = gradientFun (I := I) g
            (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch) x := by
        rw [gradientFun_const, zero_add]
  let velocityAtOne : TangentSpace I
      (intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector 1) :=
    (mfderiv 𝓘(Real, Real) I
      (intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector) 1) 1
  let velocityE : E :=
    tangentSpaceModelContinuousLinearEquiv (I := I)
      (intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector 1) velocityAtOne
  let Vx : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm velocityE
  have hgrad_br :
      gradientFun (I := I) g
          (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch) x =
        (Real.sqrt (g.inner tail.splitPoint tail.endpointVector tail.endpointVector))⁻¹ • Vx := by
    have h :=
      DifferentialGeometry.Geometry.Exponential.Inverse.grad_branchRadius (I := I) tail.branch tail.source_mem hu_pos
    rw [tail.exp_eq] at h
    dsimp only [Vx, velocityE, velocityAtOne]
    with_unfolding_all
      convert h using 1
      rfl
  have hderiv :
      deriv (F ∘ intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector) 1 =
        g.inner x (gradFun (I := I) g F x) Vx := by
    have h := deriv_comp_eq_inner_grad_velocity (I := I) g F.contMDiff
      (intrinsicGeodesic_contMDiff (I := I) g hEnorm tail.splitPoint tail.endpointVector) 1
    rw [← expMapIntrinsic_def, tail.exp_eq] at h
    dsimp only [Vx, velocityE, velocityAtOne]
    with_unfolding_all
      convert h using 1
      rfl
  change g.inner x (gradFun (I := I) g F x)
      (gradientFun (I := I) g rho x) = _
  rw [hgrad_rho, hgrad_br, map_smul, smul_eq_mul,
    tail.endpointVector_norm, hderiv]
  ring

variable [RiemannianBundle (fun y : M => TangentSpace I y)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicJacobi_linearIndependent_of_not_conj
    {ι : Type*}
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (v : ι → TangentSpace I p)
    (hv : LinearIndependent ℝ v) {t : ℝ} (ht : t ≠ 0)
    (hno : ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p (t • (u : E))) :
    LinearIndependent ℝ fun i =>
      intrinsicJacobi (I := I) g hEnorm p u (v i) t := by
  let L : E →L[ℝ] E :=
    mfderiv 𝓘(ℝ, E) I
      (fun z : E => Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
        (show TangentSpace I p from z))
      (t • (u : E))
  have hLinj : Function.Injective L := by
    unfold ConjugatePoint.IsConjVec at hno
    exact Classical.not_not.mp hno
  let a : ℝˣ := Units.mk0 t ht
  let as : ι → ℝˣ := fun _ => a
  have hscaled : LinearIndependent ℝ fun i => t • v i := by
    have has : as • v = fun i => t • v i := by
      funext i
      rfl
    rw [← has]
    exact hv.units_smul as
  have hmapped : LinearIndependent ℝ fun i => L (t • (v i : E)) :=
    hscaled.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hLinj)
  have hfield :
      (fun i => intrinsicJacobi (I := I) g hEnorm p u (v i) t) =
        fun i => L (t • (v i : E)) := by
    funext i
    unfold intrinsicJacobi
    dsimp only [L]
    apply eq_of_heq
    exact heq_of_eq
      (intrinsic_jacobi_at (I := I) g hEnorm p (u : E) (v i : E) t)
  rw [hfield]
  exact hmapped

end LeanGeometry.Riemannian
