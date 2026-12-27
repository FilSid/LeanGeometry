module

public import LeanGeometry.GMT.Varifold.Surface
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # First variation of two-dimensional varifolds in the projection model -/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Tangential divergence on position and plane, expressed by the trace
of the ambient derivative composed with the orthogonal projection. -/
@[expose] public noncomputable def surfaceVarifoldDivergence (Y : E → E)
    (q : SurfaceVarifoldPoint E) : ℝ :=
  LinearMap.trace ℝ E ((fderiv ℝ Y q.1).toLinearMap ∘ₗ q.2.val.toLinearMap)

/-- A `C¹` ambient field gives a continuous plane-sensitive trace. -/
public theorem continuous_surfaceVarifoldDivergence {Y : E → E} (hY : ContDiff ℝ 1 Y) :
    Continuous (surfaceVarifoldDivergence Y) := by
  let b := stdOrthonormalBasis ℝ E
  have hD (q : SurfaceVarifoldPoint E) :
      surfaceVarifoldDivergence Y q =
        ∑ i, ⟪b i, (fderiv ℝ Y q.1) (q.2.val (b i))⟫_ℝ :=
    LinearMap.trace_eq_sum_inner _ b
  rw [funext hD]
  refine continuous_finsetSum _ (fun i _ ↦ continuous_const.inner ?_)
  exact ((hY.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply
    ((continuous_subtype_val.comp continuous_snd).clm_apply continuous_const)

/-- Outside the ambient support of the derivative, each plane trace
vanishes. In particular its pullback is supported over the test field. -/
public theorem surfaceVarifoldDivergence_eq_zero_of_notMem_tsupport {Y : E → E}
    {q : SurfaceVarifoldPoint E} (hq : q.1 ∉ tsupport Y) :
    surfaceVarifoldDivergence Y q = 0 := by
  rw [surfaceVarifoldDivergence, fderiv_of_notMem_tsupport ℝ hq]
  simp

/-- A compactly supported ambient field has compactly supported divergence
on the varifold carrier, by compactness of the plane factor. -/
public theorem hasCompactSupport_surfaceVarifoldDivergence {Y : E → E}
    (hY : HasCompactSupport Y) : HasCompactSupport (surfaceVarifoldDivergence Y) := by
  change IsCompact (closure (support (surfaceVarifoldDivergence Y)))
  refine (isProperMap_fst_of_compactSpace.isCompact_preimage hY).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (isClosed_closure.preimage continuous_fst))
  intro q hq
  by_contra hn
  exact hq (surfaceVarifoldDivergence_eq_zero_of_notMem_tsupport hn)

variable [MeasurableSpace E] [BorelSpace E]

/-- First variation on an ambient test field. On a locally finite varifold
the divergence of every compactly supported `C¹` test is integrable. -/
@[expose] public noncomputable def surfaceVarifoldFirstVariation
    (V : Measure (SurfaceVarifoldPoint E)) (Y : E → E) : ℝ :=
  ∫ q, surfaceVarifoldDivergence Y q ∂V

/-- The first variation is additive on compactly supported `C¹` tests. -/
public theorem surfaceVarifoldFirstVariation_add
    (V : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts V]
    {Y Z : E → E} (hY : ContDiff ℝ 1 Y) (hZ : ContDiff ℝ 1 Z)
    (hYSupp : HasCompactSupport Y) (hZSupp : HasCompactSupport Z) :
    surfaceVarifoldFirstVariation V (Y + Z) =
      surfaceVarifoldFirstVariation V Y + surfaceVarifoldFirstVariation V Z := by
  have hIntY := (continuous_surfaceVarifoldDivergence hY).integrable_of_hasCompactSupport
    (μ := V) (hasCompactSupport_surfaceVarifoldDivergence hYSupp)
  have hIntZ := (continuous_surfaceVarifoldDivergence hZ).integrable_of_hasCompactSupport
    (μ := V) (hasCompactSupport_surfaceVarifoldDivergence hZSupp)
  have hEq (q : SurfaceVarifoldPoint E) : surfaceVarifoldDivergence (Y + Z) q =
      surfaceVarifoldDivergence Y q + surfaceVarifoldDivergence Z q := by
    simp only [surfaceVarifoldDivergence, fderiv_add (hY.differentiable_one _) (hZ.differentiable_one _),
      ContinuousLinearMap.toLinearMap_add, LinearMap.add_comp, map_add]
  unfold surfaceVarifoldFirstVariation
  simp_rw [hEq]
  exact integral_add hIntY hIntZ

omit [BorelSpace E] in
/-- The first variation is homogeneous in the ambient test field. -/
public theorem surfaceVarifoldFirstVariation_smul
    (V : Measure (SurfaceVarifoldPoint E)) (r : ℝ) (Y : E → E) :
    surfaceVarifoldFirstVariation V (r • Y) = r * surfaceVarifoldFirstVariation V Y := by
  have hEq (q : SurfaceVarifoldPoint E) : surfaceVarifoldDivergence (r • Y) q =
      r * surfaceVarifoldDivergence Y q := by
    rw [surfaceVarifoldDivergence, fderiv_const_smul_field]
    change LinearMap.trace ℝ E ((r • (fderiv ℝ Y q.1)).toLinearMap ∘ₗ q.2.val.toLinearMap) = _
    simp only [surfaceVarifoldDivergence, ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_comp,
      map_smul, smul_eq_mul]
  unfold surfaceVarifoldFirstVariation
  simp_rw [hEq]
  exact integral_const_mul r _

/-- Stationarity means zero first variation against every compactly
supported C¹ ambient vector field. -/
@[expose] public def IsStationarySurfaceVarifold (V : Measure (SurfaceVarifoldPoint E)) : Prop :=
  ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y → surfaceVarifoldFirstVariation V Y = 0

end LeanGeometry.Ilmanen1995
