module

public import LeanGeometry.GMT.QValued.DLSPoincareVolume
public import LeanGeometry.GMT.QValued.IntrinsicEnergy
import TauCeti.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Intrinsic scalar probes on Riemannian manifolds

DLS Definition 0.5 and the discussion following it. A frame identifies each
tangent space isometrically with ℝᵐ. The differential of every distance probe
is represented by its m components in the frame. Pairing with coordinate
vectors must give the weak partials on every relatively compact chart patch.
The frame need not be globally smooth. Membership requires the components
of the weak differentials to be in Lᵖ for Riemannian volume.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Set Metric TopologicalSpace Bundle FiberBundle TauCeti
open scoped NNReal ENNReal Topology Manifold RealInnerProductSpace

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Source m) M]
    [IsManifold 𝓘(ℝ, Source m) 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Source m) x)]
    [IsContinuousRiemannianBundle (Source m) (fun x : M => TangentSpace 𝓘(ℝ, Source m) x)]
local notation "X" => Source m
local notation "J" => 𝓘(ℝ, X)
local notation "vol" => riemannianVolume J M

attribute [local instance] matchingMetric

/-- The coordinate vector in a chart corresponding to the j-th standard basis vector. -/
@[expose] def dlsChartVector (a : M) (j : Fin m) (x : M) : TangentSpace J x :=
  (trivializationAt X (TangentSpace J) a).localFrame
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis j x

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
private theorem chartVector_norm_continuous (a : M) (j : Fin m) :
    ContinuousOn (fun x => ‖dlsChartVector (m := m) a j x‖) (chartAt X a).source := by
  have : IsManifold J (0 + 1) M := by simpa using (inferInstance : IsManifold J 1 M)
  have : IsContMDiffRiemannianBundle J 0 X (fun x : M => TangentSpace J x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  let _ : ContMDiffVectorBundle 0 X (TangentSpace J : M → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  have hc := (trivializationAt X (TangentSpace J) a).contMDiffOn_localFrame_baseSet
    (I := J) (n := 0) (EuclideanSpace.basisFun (Fin m) ℝ).toBasis j
  have hi := (ContMDiffOn.inner_bundle (IB := J) (n := 0) (F := X)
    (E := fun x : M => TangentSpace J x) hc hc).continuousOn
  rw [TangentBundle.trivializationAt_baseSet] at hi
  simpa only [dlsChartVector, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    using hi.sqrt

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- Chart coordinate vectors have uniformly bounded length on compact subsets. -/
theorem dls_chartVector_bound (a : M) {U : Set M} (hk : IsCompact (closure U))
    (hs : closure U ⊆ (chartAt X a).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ j, ‖dlsChartVector (m := m) a j x‖ ≤ C := by
  choose B hb using fun j =>
    hk.exists_bound_of_continuousOn ((chartVector_norm_continuous a j).mono hs)
  refine ⟨∑ j, |B j|,Finset.sum_nonneg fun _ _ => abs_nonneg _,fun x hx j => ?_⟩
  have he := hb j x (subset_closure hx)
  rw [Real.norm_of_nonneg (norm_nonneg _)] at he
  exact he.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))

variable {Q n : ℕ}

/-- The chart expression of a covector, specified by its orthonormal components
G, acting on the j-th coordinate vector. -/
@[expose] def dlsFramePartial (F : ∀ x : M, TangentSpace J x ≃ₗᵢ[ℝ] X)
    (a : M) (G : M → X) (j : Fin m) (y : X) : ℝ :=
  let x := (chartAt X a).symm y
  ⟪G x, F x (dlsChartVector a j x)⟫

/-- The scalar probes and their differentials in an orthonormal frame.
The weak derivative identity is imposed on all relatively compact patches,
including patches approaching the boundary of the domain. -/
@[expose] def DLSFrameGradients (F : ∀ x : M, TangentSpace J x ≃ₗᵢ[ℝ] X)
    (U : Set M) (p : ℝ≥0∞) (f : M → Sym (Source n) Q)
    (G : Sym (Source n) Q → M → X) : Prop :=
  ∀ T, MemLp (fun x => matchingDist (f x) T) p ((vol).restrict U) ∧
    MemLp (G T) p ((vol).restrict U) ∧
    ∀ (a : M) (V : Set M), IsOpen V → V ⊆ U → IsCompact (closure V) →
      closure V ⊆ (chartAt X a).source → ∀ j,
      MemLp (dlsFramePartial F a (G T) j) p (volume.restrict ((chartAt X a) '' V)) ∧
      IsWeakPartial ((chartAt X a) '' V)
        (fun y => matchingDist (f ((chartAt X a).symm y)) T) (dlsFramePartial F a (G T) j) j

/-- Simultaneous majorants of the frame components of the probe differentials. -/
@[expose] def DLSFrameBound (U : Set M) (p : ℝ≥0∞) (G : Sym (Source n) Q → M → X)
    (b : Fin m → M → ℝ) : Prop :=
  ∀ j, Majorant ((vol).restrict U) p (fun T x => |G T x j|) (b j)

/-- The least componentwise majorants, hence the intrinsic directional derivatives. -/
@[expose] def DLSLeastFrameBound (U : Set M) (p : ℝ≥0∞) (G : Sym (Source n) Q → M → X)
    (b : Fin m → M → ℝ) : Prop :=
  DLSFrameBound U p G b ∧ ∀ c, DLSFrameBound U p G c → ∀ j, b j ≤ᵐ[(vol).restrict U] c j

/-- The size of the intrinsic differential in the chosen orthonormal frame. -/
@[expose] def dlsFrameSize (b : Fin m → M → ℝ) (x : M) : ℝ :=
  ‖(WithLp.toLp 2 (fun j => b j x) : X)‖

/-- Riemannian version of DLS Definition 0.5, stated using actual chart partials
and Riemannian volume. -/
@[expose] def MemDLSRiemannianSobolev (F : ∀ x : M, TangentSpace J x ≃ₗᵢ[ℝ] X)
    (U : Set M) (p : ℝ≥0∞) (f : M → Sym (Source n) Q) : Prop :=
  letI : MeasurableSpace (Sym (Source n) Q) := borel _
  1 ≤ p ∧ AEMeasurable f ((vol).restrict U) ∧
    ∃ G, DLSFrameGradients F U p f G ∧ ∃ b, DLSFrameBound U p G b

variable {U : Set M} {p : ℝ≥0∞} {G : Sym (Source n) Q → M → Source m} {b : Fin m → M → ℝ}

/-- Existence of the intrinsic partial bounds for a family of probe differentials. -/
theorem DLSFrameBound.exists_least (hb : DLSFrameBound U p G b) (hp : 1 ≤ p)
    (hk : IsCompact (closure U)) : ∃ c, DLSLeastFrameBound U p G c := by
  let : IsFiniteMeasure ((vol).restrict U) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top hk.measure_lt_top.ne
      (measure_mono subset_closure))
  choose c hc hleast using fun j => exists_least_majorant hp ⟨b j,hb j⟩
  exact ⟨c,hc,fun d hd j => hleast j _ (hd j)⟩

theorem DLSFrameBound.memLp (hb : DLSFrameBound U p G b) :
    MemLp (dlsFrameSize b) p ((vol).restrict U) := by
  have h : MemLp (fun x => (WithLp.toLp 2 (fun j => b j x) : X)) p ((vol).restrict U) :=
    MemLp.of_eval_piLp (fun j => (hb j).1)
  exact h.norm

theorem DLSFrameBound.le_size (hb : DLSFrameBound U p G b) (T : Sym (Source n) Q) :
    ∀ᵐ x ∂(vol).restrict U, ‖G T x‖ ≤ dlsFrameSize b x := by
  filter_upwards [ae_all_iff.mpr (fun j => (hb j).2.2 T)] with x hx
  rw [dlsFrameSize,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  exact pow_le_pow_left₀ (norm_nonneg _) ((show ‖G T x j‖ ≤ b j x by
    simpa only [Real.norm_eq_abs] using hx j).trans (le_abs_self _)) _

end LeanGeometry.QValued
