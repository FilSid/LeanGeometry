module

public import LeanGeometry.GMT.QValued.DLSBranchCone
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The irreducible nonzero branches in DLS Proposition 5.1

The denominator equals the multiplicity. Simplicity of all nonzero fibers
forces the numerator and denominator to be coprime. For multiplicity at
least two, the same condition implies injectivity of the linear map.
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

/-- The homogeneous monomial with its algebraic multiplicities. -/
@[expose] def dlsMonomial (Q k : ℕ) (A : ℂ →L[ℝ] Source n) :=
  rollDisk Q (fun z => A (z^k)) ∘ dlsPlane.symm

theorem IsCircleIrreducible.cone_nodup (hf : IsCircleIrreducible 2 f)
    (α : ℝ) {x : Source 2} (hx : x ≠ 0) : (dlsAngularCone α f x).val.Nodup := by
  have hn := ((dls_circle_irreducible_iff hf.1 hf.2.1).mp hf).1
  exact Multiset.Nodup.map
    (smul_right_injective (Source n) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) α).ne')
    (hn _ (Ioc_subset_Icc_self (dlsAngle_mem _)))

variable {k : ℕ} {A : ℂ →L[ℝ] Source n}

private theorem separated_orbit
    (hn : ∀ x : Source 2, x ≠ 0 → (dlsMonomial Q k A x).val.Nodup)
    (z : ℂ) (hz : z ≠ 0) :
    Function.Injective (fun i : Fin Q => A ((dlsRootOrbit z i)^k)) := by
  have hp : dlsPlane (z^Q) ≠ 0 :=
    (map_ne_zero_iff dlsPlane dlsPlane.injective).mpr (pow_ne_zero _ hz)
  have h := hn _ hp
  simp only [dlsMonomial,Function.comp_apply,dlsPlane.symm_apply_apply,
    ← rollDisk_labels,Multiset.coe_nodup,List.nodup_ofFn] at h
  exact h

/-- The exponent of the complex power is primitive modulo the number of
sheets. Otherwise a nontrivial deck transformation identifies two sheets. -/
theorem dls_monomial_coprime (hQ : 0 < Q)
    (hn : ∀ x : Source 2, x ≠ 0 → (dlsMonomial Q k A x).val.Nodup) :
    k.Coprime Q := by
  let ω := Complex.exp (2 * Real.pi * Complex.I / Q)
  have hp : IsPrimitiveRoot ω Q := Complex.isPrimitiveRoot_exp Q hQ.ne'
  apply (hp.pow_iff_coprime hQ k).mp
  apply IsPrimitiveRoot.mk_of_lt _ hQ
  · rw [← pow_mul,mul_comm,pow_mul,hp.pow_eq_one,one_pow]
  intro j hj hj' he
  have he' : dlsRootOrbit (Q:=Q) 1 ⟨j,hj'⟩ ^ k =
      dlsRootOrbit (Q:=Q) 1 ⟨0,hQ⟩ ^ k := by
    change (1 * ω^j)^k = (1 * ω^0)^k
    rw [one_mul,← pow_mul,mul_comm,pow_mul,he,pow_zero,one_mul,one_pow]
  have hh := separated_orbit hn 1 one_ne_zero (congrArg A he')
  exact hj.ne' (congrArg Fin.val hh)

/-- A nonzero kernel vector would be the difference of two rotated
powers, contradicting separation at their common base point. -/
theorem dls_monomial_injective (hQ : 1 < Q) (hk : 0 < k)
    (hn : ∀ x : Source 2, x ≠ 0 → (dlsMonomial Q k A x).val.Nodup) :
    Function.Injective A := by
  let ω := Complex.exp (2 * Real.pi * Complex.I / Q)
  have hQ' := zero_lt_one.trans hQ
  have hp : IsPrimitiveRoot ω Q := Complex.isPrimitiveRoot_exp Q hQ'.ne'
  have hω := (hp.pow_of_coprime k (dls_monomial_coprime hQ' hn)).ne_one hQ
  intro x y hxy
  by_contra hne
  have hden := sub_ne_zero.mpr hω
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((x-y)/(ω^k-1)) hk
  have hz' : z ≠ 0 := by
    intro he
    rw [he,zero_pow hk.ne'] at hz
    exact (div_ne_zero (sub_ne_zero.mpr hne) hden) hz.symm
  have he : dlsRootOrbit (Q:=Q) z ⟨1,hQ⟩ ^ k -
      dlsRootOrbit (Q:=Q) z ⟨0,hQ'⟩ ^ k = x - y := by
    change (z * ω^1)^k - (z * ω^0)^k = _
    rw [pow_one,pow_zero,mul_one,mul_pow,← mul_sub_one,hz,div_mul_cancel₀ _ hden]
  have he' := congrArg A he
  rw [map_sub,map_sub,hxy,sub_self,sub_eq_zero] at he'
  have hh := separated_orbit hn z hz' he'
  exact one_ne_zero (congrArg Fin.val hh : (1:ℕ) = 0)

variable [NeZero n]

/-- Before using irreducibility, any nonzero lifted loop is an integral
monomial. This applies also to a lift obtained by merging two branches. -/
theorem IsCircleCover.monomial (hc : IsCircleCover 2 f γ)
    (hQ : 0 < Q) (hα : 0 < α) (hm : IsDirMinimizing 𝒟 (dlsAngularCone α f))
    (hn : ∃ x, dlsAngularCone α f x ≠ Sym.replicate Q 0) :
    ∃ k : ℕ, 0 < k ∧ α * Q = k ∧ ∃ A : ℂ →L[ℝ] Source n, A ≠ 0 ∧
      dlsBranch (α*Q) γ = (fun z => A (z^k)) ∧
      dlsAngularCone α f = dlsMonomial Q k A := by
  have hβ : 0 < α * (Q:ℝ) := by positivity
  have hne : ∃ z, dlsBranch (α*Q) γ z ≠ 0 := by
    by_contra! he
    obtain ⟨x,hx⟩ := hn
    apply hx
    rw [hc.roll_branch hQ hα,Function.comp_apply]
    apply Subtype.ext
    rw [← rollDisk_cpow_labels hQ]
    change _ = Multiset.replicate Q (0:Source n)
    simp [he,List.ofFn_const]
    rfl
  obtain ⟨k,hk,hα',A,hA,hF⟩ :=
    dls_homogeneous_harmonic_branch (hc.harmonic_branch hQ hα hm)
      (dlsBranch_zero hβ) (dlsBranch_smul hβ) hne
  refine ⟨k,hk,hα',A,hA,funext hF,?_⟩
  rw [hc.roll_branch hQ hα,funext hF]
  rfl

/-- Classification of a nonzero irreducible branch with its actual,
unreduced sheet count as denominator. -/
theorem IsCircleIrreducible.monomial (hf : IsCircleIrreducible 2 f)
    (hα : 0 < α) (hm : IsDirMinimizing 𝒟 (dlsAngularCone α f))
    (hn : ∃ x, dlsAngularCone α f x ≠ Sym.replicate Q 0) :
    ∃ k : ℕ, 0 < k ∧ α = k / (Q:ℝ) ∧ k.Coprime Q ∧
      ∃ A : ℂ →L[ℝ] Source n, A ≠ 0 ∧ (1 < Q → Function.Injective A) ∧
        dlsAngularCone α f = dlsMonomial Q k A := by
  obtain ⟨_,γ,hc⟩ := (dls_circle_irreducible_iff hf.1 hf.2.1).mp hf
  obtain ⟨k,hk,hk',A,hA,_,he⟩ := hc.monomial hf.1 hα hm hn
  have hh : ∀ x, x ≠ 0 → (dlsMonomial Q k A x).val.Nodup := by
    rw [← he]
    exact fun _ hx => hf.cone_nodup α hx
  have hQ : (Q:ℝ) ≠ 0 := by exact_mod_cast hf.1.ne'
  exact ⟨k,hk,(eq_div_iff hQ).mpr hk',dls_monomial_coprime hf.1 hh,A,hA,
    fun h => dls_monomial_injective h hk hh,he⟩

end LeanGeometry.QValued
