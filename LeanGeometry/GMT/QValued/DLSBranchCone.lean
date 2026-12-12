module

public import LeanGeometry.GMT.QValued.DLSBranchGradient
public import LeanGeometry.GMT.QValued.DLSBranchLift
public import LeanGeometry.GMT.QValued.DLSBranchJoin
public import LeanGeometry.GMT.QValued.DLSHomogeneityHeight
import LeanGeometry.GMT.QValued.DLSTraceBall
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Rolling up the homogeneous extension of a lifted loop

The degree in the covering plane is multiplied by the number of sheets.
The construction commutes with arbitrary Sobolev sums, so every summand
of a homogeneous minimizer is again a homogeneous minimizer.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "𝔻" => (ball (0:ℂ) 1)
local notation "𝔹" => (ball (0:Source 2) 1)
local notation "𝒟" => (dlsUnitBall (Source 2))
variable {n Q K L : ℕ} {α : ℝ} {f : ℝ → Sym (Source n) Q}
    {g : ℝ → Sym (Source n) K} {h : ℝ → Sym (Source n) L}
    {γ : ℝ → Source n}

/-- Homogeneous extension of a multivalued loop in the Euclidean plane. -/
@[expose] def dlsAngularCone (α : ℝ) (f : ℝ → Sym (Source n) Q) (x : Source 2) :=
  dilate (‖x‖ ^ α) (f (dlsAngle (dlsPlane.symm x)))

theorem dlsAngularCone_join (hc : K + L = Q)
    (he : ∀ t ∈ 𝓘, (g t).val + (h t).val = (f t).val) :
    dlsAngularCone α f = fun x => dlsJoin hc (dlsAngularCone α g x) (dlsAngularCone α h x) := by
  funext x
  apply Subtype.ext
  rw [dlsJoin_val]
  let t := dlsAngle (dlsPlane.symm x)
  let s := fun y : Source n => ‖x‖ ^ α • y
  change (f t).val.map s = (g t).val.map s + (h t).val.map s
  rw [← he t (Ioc_subset_Icc_self (dlsAngle_mem _)),Multiset.map_add]

private theorem roll_branch_scale (hQ : 0 < Q) (hα : 0 < α)
    (r : ℝ) (hr : 0 ≤ r) (z : ℂ) :
    rollDisk Q (dlsBranch (α*Q) γ) (((r:ℂ)^Q) * z) =
      dilate ((r^Q)^α) (rollDisk Q (dlsBranch (α*Q) γ) z) := by
  obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z hQ
  have hp : 0 < α * (Q:ℝ) := by positivity
  rw [← mul_pow]
  apply Subtype.ext
  change (rollDisk Q (dlsBranch (α*Q) γ) (((r:ℂ)*w)^Q)).val =
    Multiset.map (((r^Q)^α) • ·) (rollDisk Q (dlsBranch (α*Q) γ) (w^Q)).val
  rw [← rollDisk_labels,← rollDisk_labels,
    Multiset.map_coe,← List.ofFn_comp']
  apply congrArg (fun F : Fin Q → Source n => (List.ofFn F : Multiset (Source n)))
  funext i
  have he : dlsRootOrbit ((r:ℂ)*w) i = r • dlsRootOrbit w i := by
    rw [dlsRootOrbit,Complex.real_smul,dlsRootOrbit,mul_assoc]
  rw [he]
  rcases hr.eq_or_lt with h|h
  · subst r
    simp [dlsBranch_zero hp,zero_pow hQ.ne',Real.zero_rpow hα.ne']
  rw [dlsBranch_smul hp _ _ h,mul_comm α,Real.rpow_natCast_mul h.le]

/-- The complex-root formula for the entire cone, with no branch cut
or exceptional rays in the identity. -/
theorem IsCircleCover.roll_branch (hc : IsCircleCover 2 f γ)
    (hQ : 0 < Q) (hα : 0 < α) :
    dlsAngularCone α f = rollDisk Q (dlsBranch (α*Q) γ) ∘ dlsPlane.symm := by
  have hp : 0 < α * (Q:ℝ) := by positivity
  have he (t : ℝ) (ht : t ∈ 𝓘) :
      rollDisk Q (dlsBranch (α*Q) γ) (dlsPhase t) = f t := by
    rw [dlsPhase,rollDisk_circle hQ]
    have hv (i : Fin Q) :
        dlsBranch (α*Q) γ (dlsPhase (dlsRootAngle i t)) = γ (dlsRootAngle i t) := by
      simpa using dlsBranch_polar hp hc.2.1 zero_le_one (dlsRootAngle_mem i ht)
    have hfun : (fun i : Fin Q => dlsBranch (α*Q) γ (Complex.exp
        ((dlsRootAngle i t:ℂ)*Complex.I))) = fun i => γ (dlsRootAngle i t) := funext hv
    apply Sym.ext
    unfold rollCircle
    simp only [hfun]
    exact hc.2.2.2.2.2.2 t ht
  funext x
  let z := dlsPlane.symm x
  let r := ‖z‖ ^ (Q:ℝ)⁻¹
  have hr : 0 ≤ r := Real.rpow_nonneg (norm_nonneg _) _
  have hpow : r^Q = ‖z‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) hQ.ne'
  have h := roll_branch_scale (γ:=γ) hQ hα r hr (dlsPhase (dlsAngle z))
  rw [← Complex.ofReal_pow,hpow,dlsPhase_dlsAngle,
    he _ (Ioc_subset_Icc_self (dlsAngle_mem _))] at h
  unfold z at h
  rw [dlsPlane.symm.norm_map] at h
  exact h.symm

variable [NeZero n]

/-- The homogeneous cone of any positive degree over a Sobolev loop lies
in W¹,². No lower bound on the degree other than positivity is needed. -/
theorem IsCircleSobolev.cone (hf : IsCircleSobolev 2 f) (hQ : 0 < Q) (hα : 0 < α) :
    MemMetricSobolev 𝔹 2 (dlsAngularCone α f) := by
  induction Q using Nat.strong_induction_on with
  | ind Q ih =>
    by_cases hs : IsCircleReducible 2 f
    · obtain ⟨K,L,hK,hL,hc,g,h,hg,hh,he⟩ := hs
      obtain ⟨_,_,b,hb⟩ := ih K (by omega) hg hK
      obtain ⟨_,_,c,hc'⟩ := ih L (by omega) hh hL
      rw [dlsAngularCone_join hc he]
      exact (hb.join (Ω:=𝒟) hc' isBounded_ball one_le_two hc).memMetric one_le_two
    · obtain ⟨_,γ,hc⟩ := (dls_circle_irreducible_iff hQ hf).mp ⟨hQ,hf,hs⟩
      rw [hc.roll_branch hQ hα]
      have hβ : 0 < α * (Q:ℝ) := by positivity
      have hG := dlsBranch_gradient hβ hc.2.2.2.1 hc.2.1 hc.2.2.2.2.2.1
      exact (dls_lemma_3_12_interior hQ hG).1

/-- A decomposition of the circular datum produces minimizing cones. -/
theorem dls_minimizing_cone_split (hα : 0 < α)
    (hm : IsDirMinimizing 𝒟 (dlsAngularCone α f)) (hK : 0 < K) (hL : 0 < L)
    (hc : K + L = Q) (hg : IsCircleSobolev 2 g) (hh : IsCircleSobolev 2 h)
    (he : ∀ t ∈ 𝓘, (g t).val + (h t).val = (f t).val) :
    IsDirMinimizing 𝒟 (dlsAngularCone α g) ∧ IsDirMinimizing 𝒟 (dlsAngularCone α h) := by
  have : NeZero K := ⟨hK.ne'⟩
  have : NeZero L := ⟨hL.ne'⟩
  rw [dlsAngularCone_join hc he] at hm
  exact hm.of_join (IsDLSLipschitzDomain.ball (n:=1) _ _) isBounded_ball
    (hg.cone hK hα) (hh.cone hL hα)

/-- Lift any parametrization of a minimizing cone, including a reducible
one, to a single-valued harmonic map. -/
theorem IsCircleCover.harmonic_branch (hc : IsCircleCover 2 f γ)
    (hQ : 0 < Q) (hα : 0 < α) (hm : IsDirMinimizing 𝒟 (dlsAngularCone α f)) :
    InnerProductSpace.HarmonicOnNhd (dlsBranch (α*Q) γ) 𝔻 := by
  rw [hc.roll_branch hQ hα] at hm
  have hβ : 0 < α * (Q:ℝ) := by positivity
  have hG := dlsBranch_gradient hβ hc.2.2.2.1 hc.2.1 hc.2.2.2.2.2.1
  have hγ := hc.2.2.2.1.continuousOn
  rw [uIcc_of_le (show 0 ≤ 𝓛 by positivity)] at hγ
  exact dls_rolled_branch_harmonic hQ hG
    ((dlsBranch_continuous hβ hc.2.1 hγ).mono ball_subset_closedBall) hm

end LeanGeometry.QValued
