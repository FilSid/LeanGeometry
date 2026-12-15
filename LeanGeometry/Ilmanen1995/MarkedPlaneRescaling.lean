module

public import LeanGeometry.Ilmanen1995.MarkedPlaneDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Spatial rescaling of marked planes and disks -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- A further centered zoom multiplies the two original length scales
without changing the plane coordinate. -/
public theorem parabolicSurfaceVarifoldRescale_zero_comp (x : E) (a b : ℝ)
    (V : Measure (SurfaceVarifoldPoint E)) :
    parabolicSurfaceVarifoldRescale 0 b (parabolicSurfaceVarifoldRescale x a V) =
      parabolicSurfaceVarifoldRescale x (a*b) V := by
  let f (q : SurfaceVarifoldPoint E) := (a⁻¹ • (q.1-x),q.2)
  let g (q : SurfaceVarifoldPoint E) := (b⁻¹ • q.1,q.2)
  have hf : Measurable f :=
    (measurable_const.smul (measurable_fst.sub_const _)).prodMk measurable_snd
  have hg : Measurable g := (measurable_const.smul measurable_fst).prodMk measurable_snd
  have he : g ∘ f = (fun q : SurfaceVarifoldPoint E ↦ ((a*b)⁻¹ • (q.1-x),q.2)) := by
    simp only [comp_def,g,f,smul_smul,mul_inv_rev]
  simp only [parabolicSurfaceVarifoldRescale,sub_zero]
  change ENNReal.ofReal (b⁻¹ ^ 2) • (ENNReal.ofReal (a⁻¹ ^ 2) • V.map f).map g = _
  rw [Measure.map_smul _ hg.aemeasurable,Measure.map_map hg hf,he,smul_smul,
    ← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow,mul_inv_rev]

/-- Marked plane area is unchanged by centered area rescaling. -/
public theorem SurfacePlane.parabolicSurfaceVarifoldRescale_markedArea
    (Q : SurfacePlane E) {a : ℝ} (ha : 0 < a) :
    parabolicSurfaceVarifoldRescale 0 a Q.markedArea = Q.markedArea := by
  let f (q : SurfaceVarifoldPoint E) := (a⁻¹ • q.1,q.2)
  let g (x : E) := (x,Q)
  let u (x : E) := a⁻¹ • x
  have hf : Measurable f := (measurable_const.smul measurable_fst).prodMk measurable_snd
  have hg : Measurable g := measurable_id.prodMk measurable_const
  have hu : Measurable u := measurable_const.smul measurable_id
  let A := {x | Q.val x = x}
  have hA : MeasurableSet A := (isClosed_eq Q.val.continuous continuous_id).measurableSet
  have he : u '' A = A := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change Q.val (a⁻¹ • y) = a⁻¹ • y
      rw [map_smul,show Q.val y = y from hy]
    · intro hx
      refine ⟨a • x,?_,inv_smul_smul₀ ha.ne' x⟩
      change Q.val (a • x) = a • x
      rw [map_smul,show Q.val x = x from hx]
  have hd : ENNReal.ofReal (a⁻¹ ^ 2) • Q.area.map u = Q.area := by
    exact (dilateAreaMeasure_restrict_area (inv_pos.mpr ha) hA).trans
      (congrArg (Measure.restrict (μHE[2] : Measure E)) he)
  simp only [parabolicSurfaceVarifoldRescale,sub_zero]
  change ENNReal.ofReal (a⁻¹ ^ 2) • (Q.area.map g).map f = Q.area.map g
  rw [Measure.map_map hf hg,show f ∘ g = g ∘ u from rfl,← Measure.map_map hg hu,
    ← Measure.map_smul _ hg.aemeasurable,hd]

private theorem rescale_restrict_markedBall
    (Q : SurfacePlane E) {a : ℝ} (ha : 0 < a) (V : Measure (SurfaceVarifoldPoint E)) :
    (parabolicSurfaceVarifoldRescale 0 a V).restrict (Q.markedBall 1) =
      parabolicSurfaceVarifoldRescale 0 a (V.restrict (Q.markedBall a)) := by
  let f (q : SurfaceVarifoldPoint E) := (a⁻¹ • q.1,q.2)
  have hf : Measurable f := (measurable_const.smul measurable_fst).prodMk measurable_snd
  have hpre : f ⁻¹' Q.markedBall 1 = Q.markedBall a := by
    ext q
    simp only [mem_preimage,SurfacePlane.markedBall,mem_ofPred_eq,f,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr ha).le,inv_mul_le_iff₀ ha,mul_one]
  simp only [parabolicSurfaceVarifoldRescale,sub_zero]
  change (ENNReal.ofReal (a⁻¹ ^ 2) • V.map f).restrict _ = _
  rw [Measure.restrict_smul,Measure.restrict_map hf (Q.isCompact_markedBall 1).measurableSet,hpre]

/-- A multiplicity on the unit disk of a rescaled varifold gives the
same multiplicity on the corresponding original disk. -/
public theorem SurfacePlane.restrict_markedBall_of_rescale
    (Q : SurfacePlane E) {a : ℝ} (ha : 0 < a) {V : Measure (SurfaceVarifoldPoint E)}
    {n : ℝ≥0∞}
    (h : (parabolicSurfaceVarifoldRescale 0 a V).restrict (Q.markedBall 1) =
      n • Q.markedArea.restrict (Q.markedBall 1)) :
    V.restrict (Q.markedBall a) = n • Q.markedArea.restrict (Q.markedBall a) := by
  have hinv (U : Measure (SurfaceVarifoldPoint E)) :
      parabolicSurfaceVarifoldRescale 0 a⁻¹ (parabolicSurfaceVarifoldRescale 0 a U) = U := by
    rw [parabolicSurfaceVarifoldRescale_zero_comp,mul_inv_cancel₀ ha.ne']
    simp [parabolicSurfaceVarifoldRescale]
  have hsmul (U : Measure (SurfaceVarifoldPoint E)) :
      parabolicSurfaceVarifoldRescale 0 a (n • U) = n • parabolicSurfaceVarifoldRescale 0 a U := by
    have hf : Measurable (fun q : SurfaceVarifoldPoint E ↦ (a⁻¹ • (q.1-0),q.2)) :=
      (measurable_const.smul (measurable_fst.sub_const _)).prodMk measurable_snd
    rw [parabolicSurfaceVarifoldRescale,Measure.map_smul _ hf.aemeasurable,smul_comm]
    rfl
  have h' : parabolicSurfaceVarifoldRescale 0 a (V.restrict (Q.markedBall a)) =
      parabolicSurfaceVarifoldRescale 0 a (n • Q.markedArea.restrict (Q.markedBall a)) := by
    rw [hsmul,← rescale_restrict_markedBall _ ha,← rescale_restrict_markedBall _ ha,
      Q.parabolicSurfaceVarifoldRescale_markedArea ha,h]
  exact (hinv _).symm.trans ((congrArg (parabolicSurfaceVarifoldRescale 0 a⁻¹) h').trans (hinv _))

end LeanGeometry.Ilmanen1995
