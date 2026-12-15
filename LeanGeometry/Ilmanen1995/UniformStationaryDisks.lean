module

public import LeanGeometry.Ilmanen1995.PlaneSumSupport
import Mathlib.Tactic.Positivity
import LeanGeometry.Ilmanen1995.PlanarStationaryMarks

/-! # Rigidity of stationary measures with uniform disk areas -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

variable {V : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts V]

/-- Equality of all disk areas about one center forces every support
mark to contain its displacement from that center. -/
public theorem IsStationarySurfaceVarifold.mark_fixes_sub_of_disk_mass
    (h : IsStationarySurfaceVarifold V) {y : E} {d : ℝ} (hd : 0 ≤ d)
    (hm : ∀ R : ℝ, 0 < R →
      surfaceVarifoldMass V (Metric.ball y R) = ENNReal.ofReal ((Real.pi*R^2)*d))
    {q : SurfaceVarifoldPoint E} (hq : q ∈ V.support) :
    q.2.val (q.1 - y) = q.1 - y := by
  let U := parabolicSurfaceVarifoldRescale y 1 V
  let : IsFiniteMeasureOnCompacts U :=
    isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale y zero_lt_one V
  have hu : IsStationarySurfaceVarifold U := by
    intro Y hY hYc
    unfold U
    rw [surfaceVarifoldFirstVariation_parabolicSurfaceVarifoldRescale y 1 V hY]
    simp only [inv_one,one_smul,one_mul]
    exact h _ (hY.comp (contDiff_id.sub contDiff_const))
      (hYc.comp_homeomorph (Homeomorph.subRight y))
  have hb (R : ℝ) (hR : 0 < R) : surfaceVarifoldMass U (Metric.ball 0 R) =
      ((Real.pi*d).toNNReal : ℝ≥0∞) * ENNReal.ofReal (R^2) := by
    simp only [U,surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_ball y 0 zero_lt_one,
      smul_zero,add_zero,one_mul,inv_one,one_pow,ENNReal.ofReal_one,hm R hR]
    rw [mul_right_comm,ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi*d)]
    rfl
  have hr := ae_radialProjection_eq_of_stationary_ball_mass U hu _ hb
  have hm' : Measurable (fun p : SurfaceVarifoldPoint E ↦ (p.1-y,p.2)) :=
    (measurable_fst.sub_const y).prodMk measurable_snd
  have he : MeasurableSet {p : SurfaceVarifoldPoint E | p.2.val p.1 = p.1} :=
    measurableSet_eq_fun
      ((continuous_subtype_val.comp continuous_snd).clm_apply continuous_fst).measurable
      measurable_fst
  simp only [U,parabolicSurfaceVarifoldRescale,inv_one,one_pow,ENNReal.ofReal_one,one_smul] at hr
  rw [ae_map_iff hm'.aemeasurable he] at hr
  have hc : Continuous (fun p : SurfaceVarifoldPoint E ↦ p.1 - y) := continuous_fst.sub continuous_const
  exact Measure.support_subset_of_isClosed
    (isClosed_eq ((continuous_subtype_val.comp continuous_snd).clm_apply hc) hc) hr hq

/-- A stationary surface varifold with exact quadratic mass at every
point of its support through the origin is a single marked plane of
constant weight. Neither rectifiability nor integrality is assumed. -/
public theorem IsStationarySurfaceVarifold.eq_markedArea_of_uniform_disks
    (h : IsStationarySurfaceVarifold V)
    (h0 : (0 : E) ∈ (surfaceVarifoldMass V).support) {d : ℝ} (hd : 0 < d)
    (hm : ∀ y ∈ (surfaceVarifoldMass V).support, ∀ R : ℝ, 0 < R →
      surfaceVarifoldMass V (Metric.ball y R) = ENNReal.ofReal ((Real.pi*R^2)*d)) :
    ∃ P : SurfacePlane E, V = ENNReal.ofReal d • P.markedArea ∧
      (surfaceVarifoldMass V).support = {z | P.val z = z} := by
  have hv : V ≠ 0 := by
    intro hv
    rw [hv,surfaceVarifoldMass,Measure.map_zero,
      Measure.support_eq_empty_iff.mpr (rfl : (0 : Measure E) = 0)] at h0
    exact h0
  obtain ⟨q,hq⟩ := Set.nonempty_iff_ne_empty.mpr (mt Measure.support_eq_empty_iff.mp hv)
  let P := q.2
  obtain ⟨L,hL,hLP⟩ := P.property
  have hp : P.val q.1 = q.1 := by
    simpa only [sub_zero] using h.mark_fixes_sub_of_disk_mass hd.le (hm 0 h0) hq
  have hs : (surfaceVarifoldMass V).support ⊆ L := by
    intro z hz
    have hh : P.val (q.1 - z) = q.1 - z :=
      h.mark_fixes_sub_of_disk_mass hd.le (hm z hz) hq
    rw [map_sub,hp,sub_right_inj] at hh
    rw [SetLike.mem_coe,← Submodule.starProjection_eq_self_iff,hLP]
    exact hh
  have he : {z | P.val z = z} = (L : Set E) := by
    rw [← hLP]
    ext
    exact Submodule.starProjection_eq_self_iff
  have hm' : surfaceVarifoldMass V = ENNReal.ofReal d • P.area := by
    rw [SurfacePlane.area,he]
    exact h.mass_eq_plane_of_support_subset L hL hs (by simpa using hm 0 h0 1 zero_lt_one)
  refine ⟨P,?_,Subset.antisymm (he.symm ▸ hs) ?_⟩
  · have hf : Measurable (fun z : E ↦ (z,P)) := measurable_id.prodMk measurable_const
    rw [h.eq_map_of_support_subset_affinePlane L hL 0
      (fun z hz ↦ by rw [sub_zero]; exact hs hz),hm',
      show SurfacePlane.ofSubmodule L hL = P from Subtype.ext hLP,
      Measure.map_smul _ hf.aemeasurable,SurfacePlane.markedArea]
  · intro z hz
    rw [hm',Metric.nhds_basis_ball.mem_measureSupport]
    intro r hr
    rw [smul_apply,smul_eq_mul,P.area_ball_of_mem hz hr.le]
    positivity

end LeanGeometry.Ilmanen1995
