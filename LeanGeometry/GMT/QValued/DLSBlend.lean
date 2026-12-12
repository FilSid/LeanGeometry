module

public import LeanGeometry.GMT.QValued.DLSExtrinsic
import LeanGeometry.GMT.QValued.DLSGlobalRetraction
import LeanGeometry.GMT.QValued.DLSJoin
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Extrinsic interpolation and the derivative of an affine blend
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Metric Set Filter TauCeti
open scoped NNReal ENNReal ContDiff
attribute [local instance] matchingMetric
variable {m n N Q : ℕ}
local notation "X" => Source m
local notation "Y" => Source N
local notation "Z" => Sym (Source n) Q

/-- A short Euclidean embedding and a global Lipschitz left inverse. -/
theorem dls_lipschitz_inverse (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ (N : ℕ) (K : ℝ≥0) (ξ : Sym (Source n) Q → Source N) (ρ : Source N → Sym (Source n) Q),
      LipschitzWith 1 ξ ∧ LipschitzWith K ρ ∧ Function.LeftInverse ρ ξ := by
  obtain ⟨N,C,K,ξ,R,hC,hi,hξ,hd,hR,hr,hfix⟩ := almgren_embedding_and_retraction Q n
  choose ρ hρ using hr
  let L : ℝ≥0 := ⟨C,hC.le⟩
  refine ⟨N,L * K,ξ,ρ,hξ,LipschitzWith.of_dist_le_mul (fun x y => ?_),fun T => ?_⟩
  · have he := hd (ρ x) (ρ y)
    rw [hρ,hρ] at he
    rw [NNReal.coe_mul,mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left (hR.dist_le_mul _ _) hC.le)
  exact hi ((hρ _).trans (hfix _ (mem_range_self T)))

variable {Ω : Opens (Source m)} {u v : Source m → Source N}
    {G H : Fin m → Source m → Source N}
local notation "μ" => volume.restrict (Ω : Set X)

/-- Retraction bounds each intrinsic partial by its Lipschitz constant
times the norm of the corresponding vector derivative. -/
theorem DLSVectorGradient.retract (hu : DLSVectorGradient Ω 2 u G)
    (hb : Bornology.IsBounded (Ω : Set X)) {K : ℝ≥0} {ρ : Y → Z} (hρ : LipschitzWith K ρ) :
    IsSobolevBound Ω 2 (ρ ∘ u) (fun j x => K * ‖G j x‖) := by
  refine ⟨fun j => ⟨(hu.2 j).1.norm.const_mul _,.of_forall fun _ => by
    simp only [Pi.zero_apply]; positivity⟩,fun T => ?_⟩
  have hT : LipschitzWith K (fun z => matchingDist (ρ z) T) :=
    LipschitzWith.of_dist_le_mul fun x y => (dist_dist_dist_le_left _ _ T).trans (hρ.dist_le_mul x y)
  exact hu.lipschitz_test hb one_le_two hT

/-- Affine combination around a fixed center. -/
@[expose] def dlsBlend (c : Y) (A B : X → ℝ) (u v : X → Y) (x : X) : Y :=
  c + A x • (u x - c) + B x • (v x - c)

/-- Derivative written so the large normal term multiplies the difference
of the two boundary maps. -/
@[expose] def dlsBlendGradient (c : Y) (A B : X → ℝ) (u v : X → Y)
    (G H : Fin m → X → Y) (j : Fin m) (x : X) : Y :=
  let e := EuclideanSpace.single j (1 : ℝ)
  A x • G j x + B x • H j x +
    fderiv ℝ A x e • (u x - v x) +
    (fderiv ℝ A x e + fderiv ℝ B x e) • (v x - c)

private theorem smooth_top {A : X → ℝ} (hA : Continuous A)
    (hb : Bornology.IsBounded (Ω : Set X)) : MemLp A ∞ μ := by
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hA.continuousOn
  exact memLp_top_of_bound hA.aestronglyMeasurable C
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hC x (subset_closure hx))

private theorem blend_global (hu : DLSVectorGradient Ω 2 u G) (hv : DLSVectorGradient Ω 2 v H)
    (hb : Bornology.IsBounded (Ω : Set X)) (c : Y)
    {A B : X → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    DLSVectorGradient Ω 2 (dlsBlend c A B u v) (dlsBlendGradient c A B u v G H) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hc : MemLp (fun _ => c) 2 μ := memLp_const _
  have hAt := smooth_top hA.continuous hb
  have hBt := smooth_top hB.continuous hb
  refine ⟨(hc.add (hAt.smul (hu.1.sub hc))).add (hBt.smul (hv.1.sub hc)),fun j => ?_⟩
  let e := EuclideanSpace.single j (1 : ℝ)
  have hA' := smooth_top ((hA.continuous_fderiv (by simp)).clm_apply (continuous_const (y:=e))) hb
  have hB' := smooth_top ((hB.continuous_fderiv (by simp)).clm_apply (continuous_const (y:=e))) hb
  refine ⟨(((hAt.smul (hu.2 j).1).add (hBt.smul (hv.2 j).1)).add
    (hA'.smul (hu.1.sub hv.1))).add ((hA'.add hB').smul (hv.1.sub hc)),?_⟩
  have hw : HasWeakLineDerivOn volume Ω (fun _ => c) (fun _ => 0) e :=
    hasWeakLineDerivOn_const c
  have hf := (((hu.2 j).2.sub hw).contDiff_smul hA)
  have hg := (((hv.2 j).2.sub hw).contDiff_smul hB)
  refine ((hw.add hf).add hg).congr_ae_deriv (.of_forall fun x => ?_)
  simp only [dlsBlendGradient,Pi.add_apply,Pi.sub_apply,zero_add,sub_zero]
  module

/-- The same product rule for weights smooth near the closure of a bounded open set. -/
theorem DLSVectorGradient.blend (hu : DLSVectorGradient Ω 2 u G) (hv : DLSVectorGradient Ω 2 v H)
    (hb : Bornology.IsBounded (Ω : Set X)) (c : Y)
    {A B : X → ℝ} {V : Set X} (hV : IsOpen V) (hsub : closure (Ω : Set X) ⊆ V)
    (hA : ContDiffOn ℝ ∞ A V) (hB : ContDiffOn ℝ ∞ B V) :
    DLSVectorGradient Ω 2 (dlsBlend c A B u v) (dlsBlendGradient c A B u v G H) := by
  obtain ⟨A',hA',_,_,_,ha⟩ := hA.exists_contDiff_eventuallyEq_on_isCompact hb.isCompact_closure hV hsub
  obtain ⟨B',hB',_,_,_,hh⟩ := hB.exists_contDiff_eventuallyEq_on_isCompact hb.isCompact_closure hV hsub
  have hg := blend_global hu hv hb c hA' hB'
  have he : dlsBlend c A' B' u v =ᵐ[μ] dlsBlend c A B u v := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [dlsBlend,dlsBlend,(ha x (subset_closure hx)).eq_of_nhds,(hh x (subset_closure hx)).eq_of_nhds]
  refine ⟨hg.1.ae_eq he,fun j => ?_⟩
  have he' : dlsBlendGradient c A' B' u v G H j =ᵐ[μ] dlsBlendGradient c A B u v G H j := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have h₁ := ha x (subset_closure hx)
    have h₂ := hh x (subset_closure hx)
    simp only [dlsBlendGradient,h₁.eq_of_nhds,h₂.eq_of_nhds,h₁.fderiv_eq,h₂.fderiv_eq]
  exact ⟨(hg.2 j).1.ae_eq he',((hg.2 j).2.congr_ae he).congr_ae_deriv he'⟩

end LeanGeometry.QValued
