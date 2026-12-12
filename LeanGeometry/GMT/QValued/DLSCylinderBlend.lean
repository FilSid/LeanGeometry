module

public import LeanGeometry.GMT.QValued.DLSCylinderSlab
public import LeanGeometry.GMT.QValued.DLSBlend
import LeanGeometry.GMT.QValued.DLSJoin
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# End caps for cylindrical competitors

A smooth axial cutoff blends the two embedded maps. On the middle slab
the result is precisely the lifted competitor. Outside the two transition
intervals it is precisely the original map. The two end profiles are fixed
up to translations, so their cost is independent of the cylinder length.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {a b : ℝ} {U : Opens (Source m)}
local notation "X" => Source m
local notation "Y" => Source (m+1)
local notation "Z" => Sym (Source n) Q
local notation "μ" => volume.restrict (U : Set X)
local notation "ν" => volume.restrict (Ioo a b)
local notation "P" => ℝ × X
local notation "C" => (dlsCylCons (m:=m))
local notation "V" => dlsCylinder a b U
local notation "λV" => volume.restrict (dlsCylinder a b U : Set Y)
variable {N : ℕ} {ξ : Sym (Source n) Q → Source N} {ρ : Source N → Sym (Source n) Q}
  {K : ℝ≥0} {L : ℝ} {f g : Source m → Sym (Source n) Q}
local notation "W" => dlsCylinder (-2) (L+2) U

private def capWeight (L : ℝ) (t : ℝ) :=
  Real.smoothTransition (t+1) * Real.smoothTransition (L+1-t)

private def cylWeight (L : ℝ) (y : Y) := capWeight L ((C).symm y).1

/-- Interpolation between two cylindrical configurations with a central
interval of length L on which the second map is used verbatim. -/
def dlsCylBlend (ξ : Z → Source N) (ρ : Source N → Z) (L : ℝ) (f g : X → Z) :=
  ρ ∘ dlsBlend 0 (fun y => 1-cylWeight L y) (cylWeight L)
    (ξ ∘ dlsCylLift f) (ξ ∘ dlsCylLift g)

theorem dlsCylBlend_sobolev (hU : IsBounded (U : Set X))
    (hξ : LipschitzWith 1 ξ) (hρ : LipschitzWith K ρ)
    (hf : MemMetricSobolev U 2 f) (hg : MemMetricSobolev U 2 g)
    (hL : 0 ≤ L) : MemMetricSobolev W 2 (dlsCylBlend ξ ρ L f g) := by
  have hb := dlsCylinder_bounded (a:=-2) (b:=L+2) hU
  have ht : -2 ≤ L+2 := by linarith
  obtain ⟨B,hB⟩ := (hf.cylLift ht).2.2
  obtain ⟨D,hD⟩ := (hg.cylLift ht).2.2
  obtain ⟨G,hG⟩ := hB.vectorGradient (Ω:=W) hb one_le_two hξ
  obtain ⟨H,hH⟩ := hD.vectorGradient (Ω:=W) hb one_le_two hξ
  have h : ContDiff ℝ ∞ (cylWeight (m:=m) L) := by
    have ht : ContDiff ℝ ∞ (fun y : Y => ((C).symm y).1) :=
      contDiff_fst.comp (C).symm.contDiff
    exact (Real.smoothTransition.contDiff.comp (ht.add contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub ht))
  have hw := hG.blend (A:=fun y => 1-cylWeight L y) hH hb 0 isOpen_univ (subset_univ _)
    (contDiff_const.sub h).contDiffOn h.contDiffOn
  exact (hw.retract hb hρ).memMetric one_le_two

private theorem cap_formula (t : ℝ) (x : X) :
    dlsCylBlend ξ ρ L f g (C (t,x)) =
      ρ ((1-capWeight L t) • ξ (f x) + capWeight L t • ξ (g x)) := by
  simp [dlsCylBlend,dlsBlend,cylWeight]

theorem dlsCylBlend_middle (hi : Function.LeftInverse ρ ξ) {t : ℝ} (ht : t ∈ Icc 0 L) (x : X) :
    dlsCylBlend ξ ρ L f g (C (t,x)) = g x := by
  have hh : capWeight L t = 1 := by
    have h₁ := ht.1
    have h₂ := ht.2
    rw [capWeight,Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith),mul_one]
  simp [cap_formula,hh,hi _]

theorem dlsCylBlend_bottom (hL : 0 ≤ L) {t : ℝ} (ht : t ≤ 0) (x : X) :
    dlsCylBlend ξ ρ L f g (C (t,x)) = dlsCylBlend ξ ρ 0 f g (C (t,x)) := by
  have hh : capWeight L t = capWeight 0 t := by
    unfold capWeight
    rw [Real.smoothTransition.one_of_one_le (x:=L+1-t) (by linarith),
      Real.smoothTransition.one_of_one_le (x:=0+1-t) (by linarith)]
  rw [cap_formula,cap_formula,hh]

theorem dlsCylBlend_top (hL : 0 ≤ L) {t : ℝ} (ht : L ≤ t) (x : X) :
    dlsCylBlend ξ ρ L f g (C (t,x)) = dlsCylBlend ξ ρ 0 f g (C (t-L,x)) := by
  have hh : capWeight L t = capWeight 0 (t-L) := by
    unfold capWeight
    rw [Real.smoothTransition.one_of_one_le (x:=t+1) (by linarith),
      Real.smoothTransition.one_of_one_le (x:=t-L+1) (by linarith),
      show (0:ℝ)+1-(t-L) = L+1-t by ring]
  rw [cap_formula,cap_formula,hh]

private theorem blend_eq (hi : Function.LeftInverse ρ ξ)
    {T : Set X} (he : ∀ x ∉ T, g x = f x)
    {t : ℝ} {x : X} (hx : (t,x) ∉ Icc (-1) (L+1) ×ˢ T) :
    dlsCylBlend ξ ρ L f g (C (t,x)) = f x := by
  rw [cap_formula]
  by_cases ht : x ∈ T
  · have hh : capWeight L t = 0 := by
      by_cases hs : -1 ≤ t
      · have hh : L+1 < t := lt_of_not_ge fun hh => hx ⟨⟨hs,hh⟩,ht⟩
        rw [capWeight,Real.smoothTransition.zero_of_nonpos (x:=L+1-t) (by linarith),mul_zero]
      · rw [capWeight,Real.smoothTransition.zero_of_nonpos (x:=t+1) (by linarith),zero_mul]
    simp [hh,hi _]
  rw [he x ht,← add_smul,sub_add_cancel,one_smul,hi]

theorem dlsCylBlend_trace (hU : IsBounded (U : Set X))
    (hξ : LipschitzWith 1 ξ) (hρ : LipschitzWith K ρ) (hi : Function.LeftInverse ρ ξ)
    (hf : MemMetricSobolev U 2 f) (hg : MemMetricSobolev U 2 g)
    {T : Set X} (hk : IsCompact T) (hs : T ⊆ (U : Set X)) (he : ∀ x ∉ T, g x = f x)
    (hL : 0 ≤ L) : SameSobolevTrace W (dlsCylBlend ξ ρ L f g) (dlsCylLift f) := by
  apply SameSobolevTrace.of_eq_off_compact (dlsCylBlend_sobolev hU hξ hρ hf hg hL)
    (hf.cylLift (by linarith)) ((isCompact_Icc.prod hk).image (C).continuous)
    (image_mono (prod_mono (Icc_subset_Ioo (by norm_num : (-2:ℝ) < -1)
      (show L+1 < L+2 by linarith)) hs))
  filter_upwards with y
  obtain ⟨⟨t,x⟩,rfl⟩ := (C).surjective y
  rw [(C).injective.mem_set_image,dlsCylLift_cons]
  exact blend_eq hi he

end LeanGeometry.QValued
