module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Order.Compact

/-! # Local finiteness of the two extended volume measures

A finite exponentially weighted measure on the regular locus gives
finite unweighted mass on every compact set of the ambient space. This
also works when the regular locus itself is incomplete. Compare the two
pushforwards on all Borel sets. Identifying the first pushforward with
a recursively defined Monge–Ampère product is a further step.
-/

public section
namespace LeanGeometry.Kahler
open MeasureTheory Set Real
open scoped ENNReal

/-- No separate local integrability assumption for the reference
volume is needed once proportionality is known on the regular locus. -/
theorem finite_ambient_volumes {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    {j : X → Y} (hj : Measurable j) (hr : MeasurableSet (range j))
    {F : Y → ℝ} (hc : Continuous F) {f : X → ℝ} (hf : ∀ x, F (j x) = f x)
    {V Ω : Measure X} (hm : IsFiniteMeasure
      (V.withDensity fun x ↦ ENNReal.ofReal (exp (-f x))))
    {b : ℝ} (he : V = ENNReal.ofReal (exp (-b)) • Ω) :
    V.map j = ENNReal.ofReal (exp (-b)) • Ω.map j ∧
      V.map j (range j)ᶜ = 0 ∧ Ω.map j (range j)ᶜ = 0 ∧
      IsFiniteMeasureOnCompacts (V.map j) ∧ IsFiniteMeasureOnCompacts (Ω.map j) := by
  have he' : V.map j = ENNReal.ofReal (exp (-b)) • Ω.map j := by
    rw [he, Measure.map_smul _ hj.aemeasurable]
  have hzero (μ : Measure X) : μ.map j (range j)ᶜ = 0 := by
    rw [Measure.map_apply hj hr.compl]
    simp
  have hfin : IsFiniteMeasureOnCompacts (V.map j) := by
    constructor
    intro K hk
    obtain ⟨A,hA⟩ := hk.bddAbove_image hc.continuousOn
    have hmK := hk.measurableSet
    have h := measure_lt_top (V.withDensity fun x ↦ ENNReal.ofReal (exp (-f x))) (j ⁻¹' K)
    rw [withDensity_apply _ (hj hmK)] at h
    have hle : ENNReal.ofReal (exp (-A)) * V (j ⁻¹' K) < ∞ := by
      rw [← setLIntegral_const]
      refine lt_of_le_of_lt (setLIntegral_mono' (hj hmK) ?_) h
      intro x hx
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg
        ((hf x).symm.trans_le (hA (mem_image_of_mem _ hx)))))
    rw [Measure.map_apply hj hmK]
    exact lt_top_iff_ne_top.mpr fun htop ↦ hle.ne (by
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'])
  refine ⟨he',hzero V,hzero Ω,hfin,⟨?_⟩⟩
  intro K hk
  have h : V.map j K < ∞ := hk.measure_lt_top
  rw [he',smul_apply,smul_eq_mul] at h
  exact lt_top_iff_ne_top.mpr fun htop ↦ h.ne (by
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'])

end LeanGeometry.Kahler
