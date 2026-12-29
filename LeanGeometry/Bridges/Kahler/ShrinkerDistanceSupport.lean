/-
Copyright (c) 2026 The DifferentialGeometry contributors.
Adapted from differential-geometry v1.0.0 by Yuan Liao, Ziyang Qin, Jui-Hui Chung,
Ayush Khaitan, Zhengyang Zhang, Hongzhou Lin, Zijian Zhang, Ligeng Zhu, Peng Lu,
Bennett Chow, and contributors, as credited in its CITATION.cff.
Revision 260d78bde1734eea2c25ed8b015c254d680f481f.
https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f
Original files:
  DifferentialGeometry/Geometry/Metric/RicciSoliton/ScalarLowerBound.lean
Released under the Apache License 2.0. See external/differential-geometry/LICENSE
and external/differential-geometry/NOTICE for the original license and attribution.
Modifications: extract the weighted distance argument. Use the local Calabi support and
generalize the scale and the soliton equality to a Bakry–Émery lower bound.
-/
module

public import LeanGeometry.Bridges.Kahler.ShrinkerDistanceSupportCalabi
import LeanGeometry.Bridges.Kahler.ShrinkerDistanceSeed
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.MeanCurvature
import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff

/-! # Weighted Laplacian comparison in the upper support sense

A lower bound on the Bakry–Émery Ricci tensor controls the derivative of the
Jacobi mean curvature minus the derivative of the potential along the geodesic.
The initial estimate uses only a compact ball around the base point.
-/

open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff ENNReal Manifold

namespace LeanGeometry.Riemannian

open DifferentialGeometry DifferentialGeometry.Geometry
open LeanGeometry.Kahler
open Connection Curvature Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Exponential.Variation
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Comparison.Volume.JacobiRiccati
open DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem weightedMean_antitone
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (f : C^∞⟮I, M; ℝ⟯) (a : ℝ)
    (hRicf : ∀ x (v : TangentSpace I x), a * g.inner x v v ≤
      ricciTensor g x v v + hessFun g f x v v)
    {O x : M} {r : Real}
    (tail : CalabiTail (I := I) g hEnorm O x r)
    (v : Fin (Module.finrank Real E - 1) → TangentSpace I tail.splitPoint)
    (hv : LinearIndependent Real v)
    (hperp : ∀ i, g.inner tail.splitPoint tail.endpointVector (v i) = 0)
    {s : Real} (hs : 0 < s) :
    let γ : Real → M :=
      Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector
    let V := fun i => intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (v i)
    let ell := Real.sqrt (g.inner tail.splitPoint tail.endpointVector tail.endpointVector)
    AntitoneOn
      (fun t => curveMean (I := I) g γ V t - deriv (f ∘ γ) t +
        a * ell ^ 2 * t) (Set.Icc s 1) := by
  classical
  dsimp only
  let γ : Real → M :=
    Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector
  let V : Fin (Module.finrank Real E - 1) → ∀ t, TangentSpace I (γ t) :=
    fun i => intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (v i)
  let ell : Real := Real.sqrt (g.inner tail.splitPoint tail.endpointVector tail.endpointVector)
  let z : Real → Real := fun t =>
    curveMean (I := I) g γ V t - deriv (f ∘ γ) t +
      a * ell ^ 2 * t
  have hell : 0 < ell := by
    dsimp only [ell]
    rw [tail.endpointVector_norm]
    exact tail.terminalLength_pos
  have hγInf : ContMDiff 𝓘(Real, Real) I ∞ γ :=
    Exponential.Intrinsic.Geodesic.intrinsicGeodesic_contMDiff (I := I) g hEnorm tail.splitPoint tail.endpointVector
  have hfγM : ContMDiff 𝓘(Real, Real) 𝓘(Real, Real) ∞ (f ∘ γ) :=
    f.contMDiff.comp hγInf
  have hfγ : ContDiff Real ∞ (f ∘ γ) :=
    contMDiff_iff_contDiff.mp hfγM
  have hspeed : ∀ t : Real,
      g.inner (γ t) (curveVelocity (I := I) γ t)
          (curveVelocity (I := I) γ t) = ell ^ 2 := by
    intro t
    calc
      g.inner (γ t) (curveVelocity (I := I) γ t)
          (curveVelocity (I := I) γ t) =
          g.inner tail.splitPoint tail.endpointVector tail.endpointVector := by
        exact Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm tail.splitPoint tail.endpointVector t
      _ = ell ^ 2 := (Real.sq_sqrt
        (DifferentialGeometry.metric_inner_self_nonneg (I := I) g tail.splitPoint tail.endpointVector)).symm
  have hderiv : ∀ t ∈ Set.Ioc (0 : Real) 1,
      ∃ d : ℝ, HasDerivAt z d t ∧ d ≤ 0 := by
    intro t ht
    have hγt : ContMDiffAt 𝓘(Real, Real) I (2 : WithTop ℕ∞) γ t :=
      hγInf.contMDiffAt.of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
    have hVdiff : ∀ i,
        DifferentiableAt Real (chartRepAt (I := I) γ (V i) t) t := by
      intro i
      simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm tail.splitPoint tail.endpointVector (v i) t).1
    have hDVdiff : ∀ i,
        DifferentiableAt Real
          (chartRepAt (I := I) γ
            (fun a => covDerivAlong (I := I) g γ (V i) a) t) t := by
      intro i
      simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm tail.splitPoint tail.endpointVector (v i) t).2
    have hVperp : ∀ i,
        g.inner (γ t) (curveVelocity (I := I) γ t) (V i t) = 0 := by
      intro i
      simpa only [γ, V] using
        Comparison.Volume.Bishop.intrinsicJacobi_perp_ne
          (I := I) g hEnorm tail.splitPoint tail.endpointVector (v i)
          ht.1.ne' (hperp i)
    have hDVperp : ∀ i,
        g.inner (γ t) (curveVelocity (I := I) γ t)
          (covDerivAlong (I := I) g γ (V i) t) = 0 := by
      intro i
      simpa only [γ, V] using
        intrinsicJacobi_dperp
          (I := I) g hEnorm tail.splitPoint tail.endpointVector (v i)
          ht.1.ne' (hperp i)
    have hLI : LinearIndependent Real fun i => V i t := by
      simpa only [γ, V] using
        intrinsicJacobi_linearIndependent_of_not_conj
          (I := I) g hEnorm tail.splitPoint tail.endpointVector v hv ht.1.ne'
            (tail.no_conjugate t ht)
    have hW : ∀ i j, jacobiWronskian (I := I) g γ (V i) (V j) t = 0 := by
      intro i j
      exact wronskian_eq_zero (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
        g γ (V i) (V j)
        (hγInf.of_le
          (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))))
        (fun a _ => by simpa only [γ, V] using
          (intrinsicJacobi_diff (I := I) g hEnorm tail.splitPoint tail.endpointVector (v i) a).1)
        (fun a _ => by simpa only [γ, V] using
          (intrinsicJacobi_diff (I := I) g hEnorm tail.splitPoint tail.endpointVector (v j) a).1)
        (fun a _ => by simpa only [γ, V] using
          (intrinsicJacobi_diff (I := I) g hEnorm tail.splitPoint tail.endpointVector (v i) a).2)
        (fun a _ => by simpa only [γ, V] using
          (intrinsicJacobi_diff (I := I) g hEnorm tail.splitPoint tail.endpointVector (v j) a).2)
        (fun a _ => by
          change IsJacobiAt (I := I) g
            (Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector)
            (intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (v i)) a
          exact intrinsic_jacobi
            (I := I) g hEnorm tail.splitPoint (tail.endpointVector : E) (v i : E) a)
        (fun a _ => by
          change IsJacobiAt (I := I) g
            (Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector)
            (intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (v j)) a
          exact intrinsic_jacobi
            (I := I) g hEnorm tail.splitPoint (tail.endpointVector : E) (v j : E) a)
        (by simp [V]) (by simp [V]) t ⟨ht.1.le, ht.2⟩
    have hJ : ∀ i, IsJacobiAt (I := I) g γ (V i) t := by
      intro i
      exact intrinsic_jacobi
        (I := I) g hEnorm tail.splitPoint (tail.endpointVector : E) (v i : E) t
    have hspeedPos : 0 < g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) := by
      rw [hspeed]
      positivity
    obtain ⟨e, heON, heperp⟩ :=
      Comparison.Variation.PerpendicularFrame.exists_perp_pos (I := I) g (γ t) (curveVelocity (I := I) γ t) hspeedPos
    have hmean := hasDerivAt_mean_perp (I := I) (n := (2 : WithTop ℕ∞))
      (by norm_num) g γ V t (curveVelocity (I := I) γ t) (by simp)
      hspeedPos hVperp hDVperp hγt hVdiff hDVdiff hLI hW hJ
    have hcurv := curvTrace_eq_ricci (I := I) g γ V t
      (curveVelocity (I := I) γ t) rfl (by simp) hspeedPos hVperp hLI
      e heON heperp
    have hshape := mean_sq_le_shape (I := I) g γ V t
      (curveVelocity (I := I) γ t) (by simp) hspeedPos hVperp hDVperp hLI hW
      e heON heperp
    have hshapeNonneg :
        0 ≤ Matrix.trace ((curveShape (I := I) g γ V t) ^ 2) := by
      by_cases hd0 : Module.finrank Real E - 1 = 0
      · let _ : IsEmpty (Fin (Module.finrank Real E - 1)) := by
          rw [hd0]
          exact Fin.isEmpty
        simp only [Matrix.trace, Finset.sum_of_isEmpty]
        exact le_rfl
      · have hd : 0 < Module.finrank Real E - 1 := Nat.pos_of_ne_zero hd0
        have hdR : (0 : Real) < ((Module.finrank Real E - 1 : Nat) : Real) := by
          exact_mod_cast hd
        nlinarith [sq_nonneg (curveMean (I := I) g γ V t)]
    have hpotSecond := deriv2_comp_geo (I := I) g f.contMDiff hγInf
      (Exponential.Intrinsic.Geodesic.intrinsicGeodesic_isGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector) t
    change (deriv^[2] (f ∘ γ)) t =
      hessFun (I := I) g f (γ t)
        (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t) at hpotSecond
    have hpotDeriv : HasDerivAt (deriv (f ∘ γ))
        ((deriv^[2] (f ∘ γ)) t) t := by
      have hfγ2 : ContDiff Real 2 (f ∘ γ) := hfγ.of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
      exact (hfγ2.differentiable_deriv_two t).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => a * ell ^ 2 * t)
        (a * ell ^ 2) t := by
      exact hasDerivAt_const_mul (x := t) (a * ell ^ 2)
    have hz := (hmean.sub hpotDeriv).add hlin
    refine ⟨_, hz, ?_⟩
    rw [hcurv, hpotSecond]
    have hRicf_t := hRicf (γ t) (curveVelocity (I := I) γ t)
    rw [hspeed] at hRicf_t
    linarith
  have hderivIcc : ∀ t ∈ Set.Icc s 1, ∃ d : ℝ, HasDerivAt z d t ∧ d ≤ 0 := by
    intro t ht
    exact hderiv t ⟨hs.trans_le ht.1, ht.2⟩
  have hcont : ContinuousOn z (Set.Icc s 1) := by
    intro t ht
    exact (hderivIcc t ht).choose_spec.1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn Real z (interior (Set.Icc s 1)) := by
    intro t ht
    exact (hderivIcc t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc s 1) hcont hdiff
    (fun t ht => by
      obtain ⟨d, hd, hnonpos⟩ := hderivIcc t (interior_subset ht)
      simpa only [hd.deriv] using hnonpos)
  simpa only [z] using hanti

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
/-- A lower Bakry–Émery Ricci bound gives smooth upper supports to the
distance away from a fixed ball. The bound for the weighted Laplacian is
linear in the distance, with coefficient given by the curvature bound. -/
theorem exists_weighted_distance_upper_support
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (hcomplete : RiemannianMetricComplete (I := I) g) {a : ℝ}
    (hRicf : ∀ x (v : TangentSpace I x), a * g.inner x v v ≤
      ricciTensor g x v v + hessFun g f x v v)
    (O : M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x : M,
      3 * δ ≤ (riemannianEDistOf (I := I) g O x).toReal →
      ∃ ρ : M → ℝ,
        ContMDiffAt I 𝓘(ℝ) ∞ ρ x ∧
        ρ x = (riemannianEDistOf g O x).toReal ∧
        (∀ᶠ y in 𝓝 x, (riemannianEDistOf g O y).toReal ≤ ρ y) ∧
        (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) ρ y) ∧
        MDifferentiableAt I I.tangent (T% fun y : M => gradientFun g ρ y) x ∧
        g.inner x (gradientFun g ρ x) (gradientFun g ρ x) = 1 ∧
        laplacian (leviCivitaConnection g) g ρ x -
          g.inner x (gradFun g f x) (gradientFun g ρ x) ≤
          C - a * (riemannianEDistOf g O x).toReal := by
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let _ : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun y : M => TangentSpace I y) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro y v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  obtain ⟨q, B, hq, hB, hRic, hGrad⟩ :=
    exists_ricci_and_gradient_bounds_on_closedEBall (I := I) g f hcomplete O (4 * δ)
  let d : Real := ((Module.finrank Real E - 1 : Nat) : Real)
  let C : ℝ := d / δ + d * q + B + 2 * a * δ
  refine ⟨C, ?_⟩
  intro x hx
  let r : Real := (riemannianEDistOf (I := I) g O x).toReal
  have hr : 0 < r := by
    dsimp only [r]
    linarith
  have hfin : riemannianEDist I O x ≠ (⊤ : ENNReal) :=
    Exponential.riemannianEDist_ne_top (I := I) O x
  obtain ⟨u, hexp, hlen⟩ :=
    Exponential.minExp_of_ne_top (I := I) g hEnorm O x hfin
  have hr_eq : (riemannianEDist I O x).toReal = r := by
    rfl
  have hlen' : Real.sqrt (g.inner O u u) = r := hlen.trans hr_eq
  have hs₀ : δ / r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hδ hr, (div_lt_one hr).mpr (by linarith)⟩
  obtain ⟨tail, hleft, hell⟩ :=
    exists_calabiTail_of_minimizing_vector (I := I) g hEnorm u hexp hlen' hr hr_eq.symm
      (δ / r) hs₀
  have hleft_δ : tail.initialLength = δ := by
    rw [hleft]
    field_simp [hr.ne']
  have hell_sub : tail.terminalLength = r - δ := by
    rw [hell]
    field_simp [hr.ne']
  have hell_two : 2 * δ ≤ tail.terminalLength := by
    rw [hell_sub]
    linarith
  let γ : Real → M :=
    Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector
  let s : ℝ := δ / tail.terminalLength
  let b : ℝ := (2 * δ) / tail.terminalLength
  have hs : 0 < s := div_pos hδ tail.terminalLength_pos
  have hsb : s < b := by
    dsimp only [s, b]
    exact (div_lt_div_iff_of_pos_right tail.terminalLength_pos).2 (by linarith)
  have hb_one : b ≤ 1 := by
    dsimp only [b]
    apply (div_le_iff₀ tail.terminalLength_pos).2
    simpa only [one_mul] using hell_two
  have hs_one : s ≤ 1 := by
    exact hsb.le.trans hb_one
  have hball : ∀ t ∈ Set.Icc (0 : Real) b,
      riemannianEDistOf (I := I) g O (γ t) ≤ ENNReal.ofReal (4 * δ) := by
    intro t ht
    have hellt : 0 ≤ tail.terminalLength * t :=
      mul_nonneg tail.terminalLength_pos.le ht.1
    have hdist :=
      Exponential.intrinsicGeodesic_riemannianEDist_le
        (I := I) g hEnorm tail.splitPoint tail.endpointVector
          (s := (0 : Real)) (t := t) ht.1
    have hseg :
        riemannianEDist I tail.splitPoint (γ t) ≤
          ENNReal.ofReal (tail.terminalLength * t) := by
      rw [Exponential.Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm tail.splitPoint tail.endpointVector] at hdist
      simpa only [γ, tail.endpointVector_norm, sub_zero] using hdist
    have hellb : tail.terminalLength * b = 2 * δ := by
      dsimp only [b]
      field_simp [tail.terminalLength_pos.ne']
    have hmul : tail.terminalLength * t ≤ 2 * δ := by
      calc
        tail.terminalLength * t ≤ tail.terminalLength * b :=
          mul_le_mul_of_nonneg_left ht.2 tail.terminalLength_pos.le
        _ = 2 * δ := hellb
    have hreal : tail.initialLength + tail.terminalLength * t ≤ 4 * δ := by
      rw [hleft_δ]
      linarith
    change riemannianEDist I O (γ t) ≤ ENNReal.ofReal (4 * δ)
    calc
      riemannianEDist I O (γ t) ≤
          riemannianEDist I O tail.splitPoint + riemannianEDist I tail.splitPoint (γ t) :=
        Manifold.riemannianEDist_triangle
      _ ≤ ENNReal.ofReal tail.initialLength + ENNReal.ofReal (tail.terminalLength * t) :=
        add_le_add tail.initial_edist.le hseg
      _ = ENNReal.ofReal (tail.initialLength + tail.terminalLength * t) :=
        (ENNReal.ofReal_add tail.initialLength_nonneg hellt).symm
      _ ≤ ENNReal.ofReal (4 * δ) := ENNReal.ofReal_le_ofReal hreal
  have hu_pos : 0 < g.inner tail.splitPoint tail.endpointVector tail.endpointVector := by
    apply Real.sqrt_pos.mp
    rw [tail.endpointVector_norm]
    exact tail.terminalLength_pos
  have hno : ∀ t ∈ Set.Ioo (0 : Real) b,
      ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm tail.splitPoint
        ((t • tail.endpointVector : TangentSpace I tail.splitPoint) : E) := by
    intro t ht
    exact tail.no_conjugate t ⟨ht.1, ht.2.le.trans hb_one⟩
  have hRicSeed : 0 < Module.finrank Real E - 1 →
      ∀ t ∈ Set.Ioo (0 : Real) b,
        -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2) *
            g.inner (γ t) (curveVelocity (I := I) γ t)
              (curveVelocity (I := I) γ t) ≤
          ricciTensor (I := I) g (γ t)
            (curveVelocity (I := I) γ t)
            (curveVelocity (I := I) γ t) := by
    intro hd t ht
    exact hRic hd (γ t) (hball t ⟨ht.1.le, ht.2.le⟩)
      (curveVelocity (I := I) γ t)
  obtain ⟨w, hwLI, hwperp, hmean⟩ :=
    Bishop.exists_intrMean_at_on (I := I) g hEnorm tail.splitPoint tail.endpointVector q s b
      hq hs hsb hu_pos hno hRicSeed
  dsimp only at hmean
  rw [tail.endpointVector_norm] at hmean
  have hsell : s * tail.terminalLength = δ := by
    dsimp only [s]
    field_simp [tail.terminalLength_pos.ne']
  have hmean' :
      curveMean (I := I) g γ
          (fun i => intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (w i)) s /
          tail.terminalLength ≤ d / δ + d * q := by
    dsimp only [d]
    rw [hsell] at hmean
    exact hmean
  have hmeanRaw :
      curveMean (I := I) g γ
          (fun i => intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (w i)) s ≤
        (d / δ + d * q) * tail.terminalLength :=
    (div_le_iff₀ tail.terminalLength_pos).1 hmean'
  have hγInf : ContMDiff 𝓘(Real, Real) I ∞ γ :=
    Exponential.Intrinsic.Geodesic.intrinsicGeodesic_contMDiff (I := I) g hEnorm tail.splitPoint tail.endpointVector
  have hderivSeed :=
    deriv_comp_eq_inner_grad_velocity (I := I) g f.contMDiff hγInf s
  change deriv (f ∘ γ) s =
    g.inner (γ s) (gradFun (I := I) g f (γ s))
      (curveVelocity (I := I) γ s) at hderivSeed
  have hspeedSeed :
      Real.sqrt (g.inner (γ s) (curveVelocity (I := I) γ s)
        (curveVelocity (I := I) γ s)) = tail.terminalLength := by
    have hspeed :=
      Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm tail.splitPoint tail.endpointVector s
    change g.inner (γ s) (curveVelocity (I := I) γ s)
      (curveVelocity (I := I) γ s) = g.inner tail.splitPoint tail.endpointVector tail.endpointVector at hspeed
    rw [hspeed, tail.endpointVector_norm]
  have hcs := DifferentialGeometry.Geometry.Metric.Coordinates.abs_inner_le_sqrt_mul_sqrt (I := I) g (γ s)
    (gradFun (I := I) g f (γ s)) (curveVelocity (I := I) γ s)
  change |g.inner (γ s) (gradFun (I := I) g f (γ s))
      (curveVelocity (I := I) γ s)| ≤
    Real.sqrt (normGradSqFun (I := I) g f (γ s)) *
      Real.sqrt (g.inner (γ s) (curveVelocity (I := I) γ s)
        (curveVelocity (I := I) γ s)) at hcs
  rw [← hderivSeed, hspeedSeed] at hcs
  have hgradSeed : Real.sqrt (normGradSqFun (I := I) g f (γ s)) ≤ B :=
    hGrad (γ s) (hball s ⟨hs.le, hsb.le⟩)
  have hderivAbs : |deriv (f ∘ γ) s| ≤ B * tail.terminalLength :=
    hcs.trans (mul_le_mul_of_nonneg_right hgradSeed tail.terminalLength_pos.le)
  have hpotRaw : -deriv (f ∘ γ) s ≤ B * tail.terminalLength :=
    (neg_le_abs _).trans hderivAbs
  have hanti :=
    weightedMean_antitone
      (I := I) g hEnorm f a hRicf tail w hwLI hwperp hs
  dsimp only at hanti
  rw [tail.endpointVector_norm] at hanti
  have htransport := hanti ⟨le_rfl, hs_one⟩ ⟨hs_one, le_rfl⟩ hs_one
  have hseedSigma : a * tail.terminalLength ^ 2 * s = a * tail.terminalLength * δ := by
    calc
      a * tail.terminalLength ^ 2 * s =
          a * tail.terminalLength * (s * tail.terminalLength) := by ring
      _ = a * tail.terminalLength * δ := by rw [hsell]
  dsimp only at htransport
  rw [mul_one, hseedSigma] at htransport
  change curveMean (I := I) g γ
      (fun i => intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (w i)) 1 -
        deriv (f ∘ γ) 1 + a * tail.terminalLength ^ 2 ≤
      curveMean (I := I) g γ
          (fun i => intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (w i)) s -
        deriv (f ∘ γ) s + a * tail.terminalLength * δ at htransport
  have hendpointEll :
      curveMean (I := I) g γ
          (fun i => intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (w i)) 1 -
          deriv (f ∘ γ) 1 ≤
        (d / δ + d * q + B + a * δ - a * tail.terminalLength) * tail.terminalLength := by
    nlinarith
  have hendpointRaw :
      curveMean (I := I) g γ
          (fun i => intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (w i)) 1 -
          deriv (f ∘ γ) 1 ≤
        C * tail.terminalLength - a * r * tail.terminalLength := by
    calc
      _ ≤ (d / δ + d * q + B + a * δ - a * tail.terminalLength) * tail.terminalLength :=
        hendpointEll
      _ = C * tail.terminalLength - a * r * tail.terminalLength := by
        dsimp only [C]
        rw [hell_sub]
        ring
  obtain ⟨hrho_inf, hrho_x, hupper, hrho_ev, hrho_grad,
      hgrad_norm, hlap_eq⟩ :=
    tail.calabi_support_of_frame (I := I) g hEnorm w hwLI hwperp
  let rho : M → Real := fun y =>
    tail.initialLength + Exponential.Inverse.branchRadius (I := I) g tail.branch y
  have hinner_eq := tail.inner_grad_support_eq_deriv f
  have hweighted :
      laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x -
          g.inner x (gradFun (I := I) g f x)
            (gradientFun (I := I) g rho x) ≤ C - a * r := by
    rw [hlap_eq, hinner_eq]
    rw [← sub_div]
    apply (div_le_iff₀ tail.terminalLength_pos).2
    calc
      _ ≤ C * tail.terminalLength - a * r * tail.terminalLength := hendpointRaw
      _ = (C - a * r) * tail.terminalLength := by ring
  refine ⟨rho, hrho_inf, ?_, ?_, hrho_ev, hrho_grad,
    hgrad_norm, ?_⟩
  · simpa only [r] using hrho_x
  · simpa only [riemannianEDistOf] using hupper
  · simpa only [r] using hweighted

end LeanGeometry.Riemannian
