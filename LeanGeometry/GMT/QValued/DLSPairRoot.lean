module

public import LeanGeometry.GMT.QValued.DLSPairProbe
public import LeanGeometry.GMT.QValued.DLSJoin
import LeanGeometry.GMT.QValued.DLSLipschitz
import LeanGeometry.GMT.QValued.HirschRetraction
import LeanGeometry.GMT.QValued.DLSRadialEnergy
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Two-valued square roots of smooth complex maps -/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff ComplexConjugate
attribute [local instance] matchingMetric

variable {n k : ℕ}
local notation "X" => Source 2
local notation "Y" => Source n
local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
local notation "𝔹c" => closedBall (0:X) 1
local notation "μ" => volume.restrict 𝔹
local notation "𝔻" => ball (0:ℂ) 1
local notation "e" => fun j : Fin 2 => EuclideanSpace.single j (1:ℝ)

variable {A : ℂ →L[ℝ] Source n} {W : X → ℂ} {x : X}

@[expose] def dlsOpposite (a : Y) : Sym Y 2 :=
  dlsJoin rfl (Sym.replicate 1 a) (Sym.replicate 1 (-a))

theorem dlsOpposite_neg (a : Y) : dlsOpposite (-a) = dlsOpposite a := by
  apply Subtype.ext
  simp only [dlsOpposite,dlsJoin_val,neg_neg,add_comm]

theorem dlsOpposite_dist (a b : Y) :
    dist (dlsOpposite a) (dlsOpposite b) ≤ Real.sqrt 2 * dist a b := by
  have h := matchingDist_sq_le_add
    (dlsJoin_val rfl (Sym.replicate 1 a) (Sym.replicate 1 (-a))).symm
    (dlsJoin_val rfl (Sym.replicate 1 b) (Sym.replicate 1 (-b))).symm
  rw [matchingDist_one_replicate,matchingDist_one_replicate,dist_neg_neg] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),two_mul]
  exact h

local notation "rt" => dlsRootBranch (0:Fin 2)

@[expose] def dlsPairRoot (A : ℂ →L[ℝ] Y) (W : X → ℂ) (x : X) :=
  dlsOpposite (A (rt (W x)))

theorem dlsPairRoot_eq (A : ℂ →L[ℝ] Y) {z : ℂ} (hz : z^2 = W x) :
    dlsPairRoot A W x = dlsOpposite (A z) := by
  have he : (rt (W x))^2 = z^2 := (dlsRootBranch_pow _ _).trans hz.symm
  unfold dlsPairRoot
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · rw [h]
  rw [h,map_neg,dlsOpposite_neg]

private theorem local_sqrt (hW : ContDiff ℝ 1 W) (hx : W x ≠ 0) :
    ∃ v : X → ℂ, ContDiffAt ℝ 1 v x ∧ v x = rt (W x) ∧ ∀ y, v y ^ 2 = W y := by
  let u := fun y => W y / W x
  have hu : u x ∈ Complex.slitPlane := by
    rw [show u x = 1 from div_self hx]
    exact Complex.one_mem_slitPlane
  let v := fun y => rt (W x) * (u y ^ ((↑(2:ℕ):ℂ)⁻¹))
  refine ⟨v,?_,?_,?_⟩
  · have hd : ContDiffAt ℝ 1 u x := hW.contDiffAt.div_const _
    have hr : AnalyticAt ℂ (fun z : ℂ => z ^ ((↑(2:ℕ):ℂ)⁻¹)) (u x) :=
      analyticAt_id.cpow analyticAt_const hu
    exact contDiffAt_const.mul ((hr.contDiffAt.restrict_scalars ℝ).comp x hd)
  · simp [v,u,div_self hx]
  intro y
  unfold v u
  rw [mul_pow,dlsRootBranch_pow,Complex.cpow_nat_inv_pow _ (by decide : (2:ℕ) ≠ 0),
    mul_div_cancel₀ _ hx]

theorem dlsPairRoot_continuous (A : ℂ →L[ℝ] Y) (hW : ContDiff ℝ 1 W) :
    Continuous (dlsPairRoot A W) := by
  have hcont : Continuous (dlsOpposite (n:=n)) :=
    (LipschitzWith.of_dist_le_mul (K:=⟨Real.sqrt 2,by positivity⟩) dlsOpposite_dist).continuous
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : W x = 0
  · have he : dlsPairRoot A W x = dlsOpposite (A 0) := dlsPairRoot_eq A (by simp [hx])
    rw [ContinuousAt,he]
    refine ((hcont.comp A.continuous).continuousAt (x:=(0:ℂ))).tendsto.comp
      (f:=fun y => rt (W y)) ?_
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := hW.continuous.continuousAt (x:=x) |>.norm.sqrt
    have he' (y : X) : ‖rt (W y)‖ = Real.sqrt ‖W y‖ := by
      conv_rhs => rw [← dlsRootBranch_pow (0:Fin 2) (W y),norm_pow,Real.sqrt_sq (norm_nonneg _)]
    simp_rw [he']
    simpa only [hx,norm_zero,Real.sqrt_zero] using h.tendsto
  obtain ⟨v,hv,_,he⟩ := local_sqrt hW hx
  have hf : dlsPairRoot A W = dlsOpposite ∘ A ∘ v := funext fun y => dlsPairRoot_eq A (he y)
  rw [hf]
  exact (hcont.comp A.continuous).continuousAt.comp hv.continuousAt

@[expose] def dlsRootBound (A : ℂ →L[ℝ] Y) (W : X → ℂ) (j : Fin 2) (x : X) :=
  Real.sqrt 2 * ‖A ((2 * rt (W x))⁻¹ * fderiv ℝ W x (e j))‖

private theorem local_derivative {v : X → ℂ} (hW : ContDiff ℝ 1 W) (hx : W x ≠ 0)
    (hv : ContDiffAt ℝ 1 v x) (hvx : v x = rt (W x)) (he : ∀ y, v y ^ 2 = W y) (d : X) :
    fderiv ℝ v x d = (2 * rt (W x))⁻¹ * fderiv ℝ W x d := by
  have hn : v x ≠ 0 := fun h => hx (by rw [← he,h]; norm_num)
  have h : HasDerivAt (fun t : ℝ => v (x + t • d)) (fderiv ℝ v x d) 0 :=
    (hv.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt _
  have h' : HasDerivAt (fun t : ℝ => W (x + t • d)) (fderiv ℝ W x d) 0 :=
    (hW.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _
  have hp := h.fun_mul h
  simp only [← sq,he,zero_smul,add_zero] at hp
  rw [← hvx,← hp.unique h']
  field_simp
  ring

theorem dlsPairRoot_energy (hW : ContDiff ℝ 1 W)
    (hb : ∀ j, MemLp (dlsRootBound A W j) 2 μ) :
    ∃ D, HasDirichletEnergy 𝔹 (dlsPairRoot A W) D ∧
      D ≤ ∫ x in 𝔹, ∑ j, dlsRootBound A W j x ^ 2 := by
  have hn (j) (x) : 0 ≤ dlsRootBound A W j x := by unfold dlsRootBound; positivity
  have hu : IsSobolevBound 𝒟 2 (dlsPairRoot A W) (dlsRootBound A W) := by
    refine ⟨fun j => ⟨hb j,.of_forall (hn j)⟩,fun T => ?_⟩
    apply dls_pair_scalar_bound (n:=n) (u:=fun y => dist (dlsPairRoot A W y) T) hb hn
      ((dlsPairRoot_continuous A hW).dist continuous_const) (dist (dlsOpposite (A 0)) T)
    intro x hx
    have hne : W x ≠ 0 := fun he => hx (congrArg (fun z => dist z T)
      (dlsPairRoot_eq A (W:=W) (x:=x) (z:=0) (by simp [he])))
    obtain ⟨v,hv,hvx,he⟩ := local_sqrt hW hne
    refine ⟨A ∘ v,A.contDiff.contDiffAt.comp _ hv,fun y z => ?_,fun j => ?_⟩
    · refine (dist_dist_dist_le_left _ _ _).trans ?_
      rw [dlsPairRoot_eq A (he y),dlsPairRoot_eq A (he z)]
      exact dlsOpposite_dist _ _
    rw [fderiv_comp _ A.differentiable.differentiableAt (hv.differentiableAt (by simp)),
      ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,local_derivative hW hne hv hvx he]
    exact le_rfl
  obtain ⟨D,hD,_⟩ := (hu.memMetric one_le_two).existsUnique_dirichletEnergy isOpen_ball
    isBounded_ball
  exact ⟨D,hD,hD.le_bound_integral hu⟩

end LeanGeometry.QValued
