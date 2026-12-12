module

public import LeanGeometry.GMT.QValued.Sobolev
public import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A bounded flat cusp for the boundedness caveat in DLS 2.12 / 4.9

The domain 0 < x < 1, |y| < x³ is star shaped about (2/3, 0).
Fubini reduces integration of functions of x alone to integration with
weight 2x³. Thus x⁻² and its derivative belong to L¹ but x⁻² is not in L².
-/

public section
noncomputable section
namespace LeanGeometry.QValued.DLSCusp
open MeasureTheory Set Metric TopologicalSpace
open scoped ENNReal

local notation "X" => Source 2

/-- A flat cusp, later regarded as a manifold in its own right. -/
@[expose] def domain : Opens X where
  carrier := {z | z 0 ∈ Ioo (0 : ℝ) 1 ∧ |z 1| < (z 0)^3}
  is_open' := (isOpen_Ioo.preimage (PiLp.continuous_apply _ _ 0)).inter
    (isOpen_lt (PiLp.continuous_apply _ _ 1).abs ((PiLp.continuous_apply _ _ 0).pow 3))

/-- A common center for the radial paths. -/
@[expose] def center : X := WithLp.toLp 2 ![(2/3 : ℝ),0]

theorem center_mem : center ∈ domain := by
  change (2/3 : ℝ) ∈ Ioo 0 1 ∧ |(0 : ℝ)| < (2/3)^3
  norm_num

theorem star : StarConvex ℝ center (domain : Set X) := by
  rintro z ⟨⟨h0,h1⟩,hy⟩ a b ha hb hab
  change 0 < z 0 at h0
  change z 0 < 1 at h1
  change |z 1| < z 0 ^ 3 at hy
  let u := a * (2/3) + b * z 0
  change (u ∈ Ioo (0 : ℝ) 1) ∧ |a * 0 + b * z 1| < u ^ 3
  have hpos : 0 < u := by
    rcases ha.eq_or_lt with he | he
    · have hb' : b = 1 := by linarith
      simpa [u,← he,hb'] using h0
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hlt : u < 1 := by
    dsimp [u]
    rcases hb.eq_or_lt with he | he
    · nlinarith
    nlinarith [mul_pos he (sub_pos.mpr h1)]
  refine ⟨⟨hpos,hlt⟩,?_⟩
  rw [mul_zero,zero_add,abs_mul,abs_of_nonneg hb]
  rcases hb.eq_or_lt with he | he
  · rw [← he,zero_mul]
    positivity
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hy he)
  have heq : u^3 - b * z 0 ^ 3 = (u - z 0)^2 * (u + 2 * z 0) +
      a * z 0 ^ 2 * (2 - 2 * z 0) := by
    dsimp [u]
    rw [show b = 1-a by linarith]
    ring
  exact sub_nonneg.mp (heq.symm ▸ add_nonneg (by positivity)
    (mul_nonneg (by positivity) (by linarith)))

theorem connected : IsConnected (domain : Set X) := (star.isPathConnected center_mem).isConnected

theorem bounded : Bornology.IsBounded (domain : Set X) := by
  refine (isBounded_closedBall (x := (0 : X)) (r := 2)).subset ?_
  rintro z ⟨⟨h0,h1⟩,hy⟩
  change 0 < z 0 at h0
  change z 0 < 1 at h1
  change |z 1| < z 0 ^ 3 at hy
  rw [mem_closedBall_zero_iff,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,abs_of_pos h0]
  have h : |z 1| < 1 := hy.trans_le (pow_le_one₀ h0.le h1.le)
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [abs_nonneg (z 1)]⟩

private theorem integrable_iff {f : ℝ → ℝ} (hf : Measurable f) :
    IntegrableOn (fun z : X => f (z 0)) domain volume ↔
      IntegrableOn (fun x => 2 * x^3 * |f x|) (Ioo (0 : ℝ) 1) volume := by
  let u := (domain : Set X).indicator (fun z => f (z 0))
  let g (z : ℝ × ℝ) := u (WithLp.toLp 2 ![z.1,z.2])
  have hu : Measurable u := (hf.comp (PiLp.continuous_apply _ _ 0).measurable).indicator
    domain.isOpen.measurableSet
  have hmp := (volume_preserving_finTwoArrow ℝ).symm.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have he : Integrable g (volume.prod volume) ↔ IntegrableOn (fun z : X => f (z 0))
      domain volume := (hmp.integrable_comp hu.aestronglyMeasurable).trans
        (integrable_indicator_iff domain.isOpen.measurableSet)
  have hgm : AEStronglyMeasurable g (volume.prod volume) :=
    (hu.comp hmp.measurable).aestronglyMeasurable
  have hs (x : ℝ) : (fun y => g (x,y)) =
      (Ioo (-(x^3)) (x^3)).indicator
        (fun _ => (Ioo (0 : ℝ) 1).indicator f x) := by
    funext y
    have hmem : (WithLp.toLp 2 ![x,y] : X) ∈ (domain : Set X) ↔
        x ∈ Ioo 0 1 ∧ y ∈ Ioo (-(x^3)) (x^3) :=
      and_congr_right fun _ => abs_lt
    dsimp only [g,u]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> by_cases hy : y ∈ Ioo (-(x^3)) (x^3) <;>
      simp [Set.indicator,hmem,hx,hy]
  have hi (x : ℝ) : Integrable (fun y => g (x,y)) volume := by
    rw [hs]
    exact (integrableOn_const (measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
  have hint : (fun x => ∫ y, ‖g (x,y)‖) =
      (Ioo (0 : ℝ) 1).indicator (fun x => 2*x^3*|f x|) := by
    funext x
    simp_rw [show ∀ y, g (x,y) = _ from fun y => congrFun (hs x) y,norm_indicator_eq_indicator_norm]
    rw [integral_indicator measurableSet_Ioo,setIntegral_const,Measure.real_def,Real.volume_Ioo]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have hpos : 0 < x := hx.1
      rw [indicator_of_mem hx,indicator_of_mem hx,sub_neg_eq_add,← two_mul,
        ENNReal.toReal_ofReal (by positivity),smul_eq_mul,Real.norm_eq_abs]
    rw [indicator_of_notMem hx,indicator_of_notMem hx,smul_zero]
  rw [← he,integrable_prod_iff hgm,hint,integrable_indicator_iff measurableSet_Ioo]
  exact and_iff_right (Filter.Eventually.of_forall hi)

/-- The singular scalar map. -/
@[expose] def value (z : X) : ℝ := (z 0 ^ 2)⁻¹

theorem value_integrable : IntegrableOn value domain volume := by
  apply (integrable_iff (f := fun x => (x^2)⁻¹) (by fun_prop)).mpr
  have hi : IntegrableOn (fun x : ℝ => 2*x) (Ioo 0 1) volume :=
    (continuous_const.mul continuous_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine hi.congr_fun ?_ measurableSet_Ioo
  intro x hx
  have h : 0 < x := hx.1
  dsimp only
  rw [abs_of_pos (by positivity)]
  field_simp

theorem cube_integrable : IntegrableOn (fun z : X => (z 0 ^ 3)⁻¹) domain volume := by
  apply (integrable_iff (f := fun x => (x^3)⁻¹) (by fun_prop)).mpr
  apply (integrableOn_const (measure_Ioo_lt_top.ne) (C := (2 : ℝ))).congr_fun _ measurableSet_Ioo
  intro x hx
  have h : 0 < x := hx.1
  dsimp only
  rw [abs_of_pos (by positivity)]
  field_simp

theorem value_not_memLp : ¬ MemLp value 2 (volume.restrict (domain : Set X)) := by
  intro h
  have hi := (integrable_iff (f := fun x => ((x^2)⁻¹)^2) (by fun_prop)).mp
    ((memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h)
  have hd : IntegrableOn (fun x => x ^ (-1 : ℝ)) (Ioo (0 : ℝ) 1) volume := by
    refine IntegrableOn.congr_fun (hi.const_mul (1/2)) ?_ measurableSet_Ioo
    intro x hx
    have h : 0 < x := hx.1
    dsimp only
    rw [abs_of_nonneg (sq_nonneg _),Real.rpow_neg_one]
    field_simp
  exact (lt_irrefl _) ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mp hd)

end LeanGeometry.QValued.DLSCusp
