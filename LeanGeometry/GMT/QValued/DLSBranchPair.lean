module

public import LeanGeometry.GMT.QValued.DLSBranchMerge
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The double covering for a pair of intersecting branches

Pair opposite roots of the order 2P power. Their values under the spliced
map recover precisely the original two monomials, with multiplicities.
If the sum is minimizing then the spliced lift is harmonic, so it is an
even monomial and the two pieces agree.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology NNReal
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "𝔻" => (ball (0:ℂ) 1)
local notation "𝔹" => (ball (0:Source 2) 1)
local notation "𝒟" => (dlsUnitBall (Source 2))

variable {n k P : ℕ} {A B : ℂ →L[ℝ] Source n} {v : ℂ}

private theorem pairs_eq {X : Type*} {f g h j : Fin P → X}
    (he : ∀ i, ({f i} : Multiset X) + {g i} = {h i} + {j i}) :
    (List.ofFn f : Multiset X) + (List.ofFn g : Multiset X) =
      (List.ofFn h : Multiset X) + (List.ofFn j : Multiset X) := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ]
    have aux (x : X) (s : List X) : ((x::s) : Multiset X) = {x} + (s : Multiset X) := rfl
    rw [aux,aux,aux,aux,add_add_add_comm,he 0,
      ih (f:=fun i => f i.succ) (g:=fun i => g i.succ) (h:=fun i => h i.succ)
        (j:=fun i => j i.succ) (fun i => he _)]
    ac_rfl

private theorem orbit_half (z : ℂ) (i : Fin P) :
    dlsRootOrbit z (Fin.natAdd P i) =
      -dlsRootOrbit z (i.castLE (Nat.le_add_right P P)) := by
  have hp : (P:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have h : Complex.exp (2 * Real.pi * Complex.I / (↑(P+P:ℕ):ℂ)) ^ P = -1 := by
    rw [← Complex.exp_nat_mul,← Complex.exp_pi_mul_I,Nat.cast_add,← two_mul]
    congr 1
    field_simp
  rw [dlsRootOrbit,dlsRootOrbit,Fin.val_natAdd,pow_add,h,neg_one_mul,mul_neg]
  rfl

private theorem orbit_square (z : ℂ) (i : Fin P) :
    dlsRootOrbit z (i.castLE (Nat.le_add_right P P)) ^ 2 = dlsRootOrbit (z^2) i := by
  have hp : (P:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have h : Complex.exp (2 * Real.pi * Complex.I / (↑(P+P:ℕ):ℂ)) ^ 2 =
      Complex.exp (2 * Real.pi * Complex.I / P) := by
    rw [← Complex.exp_nat_mul,Nat.cast_add,← two_mul]
    congr 1
    push_cast
    field_simp
  rw [dlsRootOrbit,dlsRootOrbit,mul_pow,← pow_mul,mul_comm _ 2,pow_mul,h]
  rfl

/-- Equation (5.4), pointwise for arbitrary collision angles. -/
theorem dlsMerge_roll (hP : 0 < P) (hv : v ≠ 0) (he : A (v^(2*k)) = B (v^(2*k))) :
    rollDisk (P+P) (dlsMerge k A B v) ∘ dlsPlane.symm =
      fun x => dlsJoin rfl (dlsMonomial P k A x) (dlsMonomial P k B x) := by
  funext x
  apply Subtype.ext
  unfold dlsMonomial
  rw [dlsJoin_val,Function.comp_apply,Function.comp_apply,Function.comp_apply]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (dlsPlane.symm x) (show 0 < P+P by omega)
  rw [← hz,← rollDisk_labels,List.ofFn_add,← Multiset.coe_add,
    show z^(P+P) = (z^2)^P by rw [← two_mul,pow_mul],
    ← rollDisk_labels,← rollDisk_labels]
  apply pairs_eq
  intro i
  rw [orbit_half,dlsMerge_pair hv he,orbit_square]

private theorem harmonic_even (hk : 0 < k)
    (hu : InnerProductSpace.HarmonicOnNhd (dlsMerge k A B v) 𝔻) (z : ℂ) :
    dlsMerge k A B v z = dlsMerge k A B v (-z) := by
  by_cases hn : ∃ w, dlsMerge k A B v w ≠ 0
  case neg =>
    push Not at hn
    rw [hn,hn]
  have h₀ : dlsMerge k A B v 0 = 0 := by
    simp [dlsMerge,zero_pow (by positivity : 2*k ≠ 0)]
  obtain ⟨j,_,hj,L,_,hL⟩ := dls_homogeneous_harmonic_branch hu h₀
    (dlsMerge_smul k A B v) hn
  have hj' : 2*k = j := by exact_mod_cast hj
  rw [hL,hL,← hj',pow_mul,pow_mul,neg_sq]

/-- If the sum is minimizing, agreement of its lifted branches at one
nonzero point implies agreement at every point of the covering plane. -/
theorem dls_pair_coincidence [NeZero n] (hP : 0 < P) (hk : 0 < k)
    (hm : IsDirMinimizing 𝒟 (fun x => dlsJoin rfl (dlsMonomial P k A x)
      (dlsMonomial P k B x))) (hv : v ≠ 0) (he : A (v^(2*k)) = B (v^(2*k))) :
    A = B := by
  rw [← dlsMerge_roll hP hv he] at hm
  obtain ⟨hc,D,hD⟩ := dlsMerge_regular hk hv he
  have h := harmonic_even hk (dls_rolled_branch_harmonic (by positivity) hD hc hm)
  ext w
  obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (show 0 < 2*k by positivity)
  have he' := dlsMerge_pair hv he z
  rw [h z,← pow_mul] at he'
  have hA : A (z^(2*k)) ∈
      ({dlsMerge k A B v (-z)} : Multiset (Source n)) + {dlsMerge k A B v (-z)} := by
    rw [he']
    simp
  have hB : B (z^(2*k)) ∈
      ({dlsMerge k A B v (-z)} : Multiset (Source n)) + {dlsMerge k A B v (-z)} := by
    rw [he']
    simp
  simp only [Multiset.mem_add,Multiset.mem_singleton,or_self] at hA hB
  rw [hA,hB]

/-- Rotating the covering plane by a root of unity merely permutes the sheets. -/
theorem dlsMonomial_rotate (hP : 0 < P) {τ : ℂ} (hτ : τ^P = 1) :
    dlsMonomial P k (B.comp ((ContinuousLinearMap.mul ℝ ℂ) (τ^k))) = dlsMonomial P k B := by
  funext x
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (dlsPlane.symm x) hP
  have hz' : (τ*z)^P = dlsPlane.symm x := by rw [mul_pow,hτ,one_mul,hz]
  apply Subtype.ext
  unfold dlsMonomial
  rw [Function.comp_apply,Function.comp_apply,
    ← hz,← rollDisk_labels,hz,← hz',← rollDisk_labels]
  apply congrArg (fun f : Fin P → Source n => (List.ofFn f : Multiset (Source n)))
  funext i
  change B (τ^k * (dlsRootOrbit z i)^k) = _
  rw [← mul_pow,dlsRootOrbit,dlsRootOrbit,mul_assoc τ]

theorem dlsMonomial_mem_iff (hP : 0 < P) (x : Source 2) (a : Source n) :
    a ∈ dlsMonomial P k A x ↔ ∃ z : ℂ, z^P = dlsPlane.symm x ∧ A (z^k) = a := by
  change a ∈ (Polynomial.nthRoots P (dlsPlane.symm x)).map (fun z => A (z^k)) ↔ _
  simp only [Multiset.mem_map,Polynomial.mem_nthRoots hP]

/-- Proposition 5.1 (c) for a minimizing pair, including single sheets.
If the two supports meet away from the center, the monomials coincide. -/
theorem dls_pair_unique [NeZero n] (hP : 0 < P) (hk : 0 < k)
    (hm : IsDirMinimizing 𝒟 (fun x => dlsJoin rfl (dlsMonomial P k A x)
      (dlsMonomial P k B x))) {x : Source 2} (hx : x ≠ 0)
    {a : Source n} (ha : a ∈ dlsMonomial P k A x) (hb : a ∈ dlsMonomial P k B x) :
    dlsMonomial P k A = dlsMonomial P k B := by
  obtain ⟨z,hz,hA⟩ := (dlsMonomial_mem_iff hP _ _).mp ha
  obtain ⟨w,hw,hB⟩ := (dlsMonomial_mem_iff hP _ _).mp hb
  have hx' : dlsPlane.symm x ≠ 0 := (map_ne_zero_iff _ dlsPlane.symm.injective).mpr hx
  have hz' : z ≠ 0 := by
    intro hh
    rw [hh,zero_pow hP.ne'] at hz
    exact hx' hz.symm
  let τ := w / z
  have hτ : τ^P = 1 := by rw [show τ = w/z from rfl,div_pow,hw,hz,div_self hx']
  have hrot := dlsMonomial_rotate (B:=B) (k:=k) hP hτ
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by norm_num)
  have hv' : v ≠ 0 := by
    intro hh
    exact hz' (by rw [← hv,hh]; norm_num)
  rw [← hrot] at hm ⊢
  apply congrArg (dlsMonomial P k)
  apply dls_pair_coincidence hP hk hm hv'
  change A (v^(2*k)) = B (τ^k * v^(2*k))
  rw [pow_mul,hv,hA,← mul_pow,div_mul_cancel₀ _ hz',hB]

end LeanGeometry.QValued
