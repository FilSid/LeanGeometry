module

public import LeanGeometry.GMT.QValued.DLSCuspDomain
import LeanGeometry.GMT.QValued.DLSScalarCalculus
import LeanGeometry.GMT.QValued.HirschRetraction
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # A one-sheet W¹,¹ map on the cusp with no L² center -/

public section
noncomputable section
namespace LeanGeometry.QValued.DLSCusp
open MeasureTheory Set Metric TopologicalSpace TauCeti Filter
open scoped ENNReal RealInnerProductSpace
attribute [local instance] matchingMetric

local notation "X" => Source 2
local notation "ν" => volume.restrict (domain : Set X)

private def bound (_ : Fin 2) (z : X) : ℝ := 2 * (z 0 ^ 3)⁻¹

private theorem scalar : DLSScalarBound domain 1 value bound := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hu : ContDiffOn ℝ 1 value (domain : Set X) :=
    (L.contDiff.contDiffOn.pow 2).inv (fun z hz => pow_ne_zero _ (show z 0 ≠ 0 from hz.1.1.ne'))
  have hd (z : X) (hz : z ∈ domain) :
      HasFDerivAt value ((-2 * (z 0 ^ 3)⁻¹) • L) z := by
    have hz' : 0 < z 0 := hz.1.1
    have h : HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-2 * (z 0 ^ 3)⁻¹) (z 0) := by
      convert (((hasDerivAt_id' (z 0)).pow 2).inv (by exact pow_ne_zero _ hz'.ne')) using 1
      norm_num
      field_simp
    have he := h.comp_hasFDerivAt (f := L) z L.hasFDerivAt
    exact he
  refine ⟨memLp_one_iff_integrable.mpr value_integrable,fun j => ?_⟩
  let w := EuclideanSpace.single j (1 : ℝ)
  let g (z : X) := (-2 * L w) * (z 0 ^ 3)⁻¹
  have hweak := ((hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) hu).hasWeakLineDerivOn w)
  refine ⟨g,memLp_one_iff_integrable.mpr (cube_integrable.const_mul _),dls_partial_of_line
    (hweak.congr_ae_deriv ?_),?_⟩
  · filter_upwards [ae_restrict_mem domain.isOpen.measurableSet] with z hz
    change ⟪gradient value z,w⟫ = _
    rw [inner_gradient_left,(hd z hz).fderiv,smul_apply,smul_eq_mul]
    dsimp [g]
    ring
  · filter_upwards [ae_restrict_mem domain.isOpen.measurableSet] with z hz
    have hz' : 0 < z 0 := hz.1.1
    have hw : |L w| ≤ 1 := by
      change |(PiLp.single 2 j 1 : X) 0| ≤ 1
      rw [PiLp.single_apply]
      split <;> norm_num
    dsimp [g,bound]
    rw [abs_mul,abs_mul,abs_of_pos (show 0 < (z 0 ^ 3)⁻¹ by positivity)]
    exact mul_le_mul_of_nonneg_right (by norm_num; linarith) (by positivity)

private theorem abs_scalar (a : ℝ) :
    DLSScalarBound domain 1 (fun z => |value z - a|) bound := by
  have hp : DLSScalarBound domain 1 (fun z => value z - a) bound := by
    simpa only [abs_one,one_mul,sub_eq_neg_add] using scalar.affine le_rfl bounded (-a) 1
  have hn : DLSScalarBound domain 1 (fun z => -(value z - a)) bound := by
    simpa using hp.affine le_rfl bounded 0 (-1)
  have he := (hp.min hn le_rfl bounded).affine le_rfl bounded 0 (-1)
  have hmin (x : ℝ) : -(min x (-x)) = |x| := by
    rcases le_total 0 x with h|h
    · rw [min_eq_right (by linarith),neg_neg,abs_of_nonneg h]
    rw [min_eq_left (by linarith),abs_of_nonpos h]
  simpa only [zero_add,neg_one_mul,abs_neg,abs_one,one_mul,hmin] using he

/-- A one-sheet map with sole value x⁻² in ℝ¹. -/
@[expose] def map (z : X) : Sym (Source 1) 1 :=
  Sym.replicate 1 (EuclideanSpace.single 0 (value z))

private theorem probe (T : Sym (Source 1) 1) :
    ∃ a : ℝ, (fun z => matchingDist (map z) T) = (fun z => |value z - a|) := by
  obtain ⟨v,rfl⟩ := Sym.oneEquiv.surjective T
  refine ⟨v 0,?_⟩
  funext z
  change matchingDist _ (Sym.replicate 1 v) = _
  rw [map,matchingDist_one_replicate,dist_eq_norm,EuclideanSpace.norm_eq]
  simp [EuclideanSpace.single,PiLp.single_apply,Real.sqrt_sq_eq_abs]

theorem euclidean_sobolev : MemMetricSobolev domain 1 map := by
  have hm : Measurable value := by unfold value; fun_prop
  have hi : Isometry (Sym.replicate 1 : Source 1 → Sym (Source 1) 1) :=
    Isometry.of_dist_eq matchingDist_one_replicate
  let : MeasurableSpace (Sym (Source 1) 1) := borel _
  let : BorelSpace (Sym (Source 1) 1) := ⟨rfl⟩
  refine ⟨le_rfl,hi.continuous.measurable.comp_aemeasurable ?_,bound,fun j => ?_,fun T => ?_⟩
  · exact (show Continuous (EuclideanSpace.single (0 : Fin 1) : ℝ → Source 1)
      from (Isometry.of_dist_eq (fun x y => by
        simp [dist_eq_norm,EuclideanSpace.norm_eq,EuclideanSpace.single,PiLp.single_apply,
          Real.norm_eq_abs,Real.sqrt_sq_eq_abs])).continuous).measurable.comp_aemeasurable hm.aemeasurable
  · refine ⟨memLp_one_iff_integrable.mpr (cube_integrable.const_mul 2),?_⟩
    filter_upwards [ae_restrict_mem domain.isOpen.measurableSet] with z hz
    have h : 0 < z 0 := hz.1.1
    change 0 ≤ 2 * (z 0 ^ 3)⁻¹
    positivity
  · obtain ⟨a,ha⟩ := probe T
    rw [ha]
    exact abs_scalar a

theorem no_center (T : Sym (Source 1) 1) :
    ¬ MemLp (fun z => matchingDist (map z) T) 2 ν := by
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr bounded.measure_lt_top.ne
  obtain ⟨a,ha⟩ := probe T
  rw [ha]
  intro h
  have hval : Measurable value := by unfold value; fun_prop
  have hdiff : MemLp (fun z => value z - a) 2 ν := by
    exact h.of_le (hval.sub measurable_const).aestronglyMeasurable
      (.of_forall fun z => by simp)
  apply value_not_memLp
  exact (hdiff.add (memLp_const a)).ae_eq (.of_forall fun z => sub_add_cancel _ _)

end LeanGeometry.QValued.DLSCusp
