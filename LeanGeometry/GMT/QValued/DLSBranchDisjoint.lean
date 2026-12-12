module

public import LeanGeometry.GMT.QValued.DLSBranchDecomposition
public import LeanGeometry.GMT.QValued.DLSBranchPair
import LeanGeometry.GMT.QValued.DLSHarmonicCounterexample
import LeanGeometry.GMT.QValued.DLSTraceBall
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Separating the distinct components of a homogeneous minimizer

The minimizing property is inherited by any pair of summands in the
expansion. At multiplicity one we include the zero sheet as a possible
summand for this test.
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
variable {Q s : ℕ} {F : Source 2 → Sym (Source n) Q}
    {l : List (ℂ →L[ℝ] Source n)}

private theorem sum_sobolev (s : ℕ)
    (h : ∀ A ∈ l, IsDirMinimizing 𝒟 (dlsMonomial P k A)) :
    ∃ u : Source 2 → Sym (Source n) (s + l.length * P),
      MemMetricSobolev 𝔹 2 u ∧
      ∀ x, (u x).val = Multiset.replicate s 0 +
        (l.map fun A => (dlsMonomial P k A x).val).sum := by
  induction l with
  | nil =>
    rw [List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact ⟨fun _ => Sym.replicate s 0,(dls_constant_minimizing (Ω:=𝒟) isBounded_ball (Sym.replicate s 0)).sobolev,
      fun x => by simp [Sym.coe_replicate]⟩
  | cons A l ih =>
    obtain ⟨u,hu,he⟩ := ih (fun B hB => h B (List.mem_cons_of_mem _ hB))
    obtain ⟨_,_,_,hb⟩ := hu
    obtain ⟨_,_,_,hc⟩ := (h A List.mem_cons_self).sobolev
    have hj : s + l.length * P + P = s + (A::l).length * P := by
      rw [List.length_cons,add_mul,one_mul,add_assoc]
    refine ⟨_,(hb.join (Ω:=𝒟) hc isBounded_ball one_le_two hj).memMetric one_le_two,fun x => ?_⟩
    rw [dlsJoin_val,he,List.map_cons,List.sum_cons]
    ac_rfl

private theorem first_pair (hP : 0 < P) (hm : IsDirMinimizing 𝒟 F)
    (hs : s + (A::B::l).length * P = Q)
    (h : ∀ A' ∈ A::B::l, IsDirMinimizing 𝒟 (dlsMonomial P k A'))
    (he : ∀ x ∈ 𝔹, Multiset.replicate s 0 +
      ((A::B::l).map fun A' => (dlsMonomial P k A' x).val).sum = (F x).val) :
    IsDirMinimizing 𝒟 (fun x => dlsJoin rfl (dlsMonomial P k A x) (dlsMonomial P k B x)) := by
  let g := fun x => dlsJoin rfl (dlsMonomial P k A x) (dlsMonomial P k B x)
  obtain ⟨u,hu,he'⟩ := sum_sobolev (l:=l) s (k:=k) (P:=P) (fun C hC => h C (by simp [hC]))
  have hv : ∀ x ∈ 𝔹, (g x).val + (u x).val = (F x).val := by
    intro x hx
    rw [← he x hx,he']
    simp only [g,dlsJoin_val,List.map_cons,List.sum_cons]
    ac_rfl
  have hsum : P + P + (s + l.length * P) = Q := by
    simp only [List.length_cons,add_mul,one_mul] at hs
    omega
  rcases Nat.eq_zero_or_pos (s + l.length * P) with h0|hpos
  · rw [h0,add_zero] at hsum
    clear hs
    subst Q
    refine hm.congr_ae (g:=g) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hzero : (u x).val = 0 := Multiset.card_eq_zero.mp ((u x).property.trans h0)
    apply Subtype.ext
    exact (hv x hx).symm.trans (by rw [hzero,add_zero])
  have : NeZero (P+P) := ⟨by omega⟩
  have : NeZero (s + l.length * P) := ⟨hpos.ne'⟩
  have hg : MemMetricSobolev 𝔹 2 g := by
    obtain ⟨_,_,_,ha⟩ := (h A (by simp)).sobolev
    obtain ⟨_,_,_,hb⟩ := (h B (by simp)).sobolev
    exact (ha.join (Ω:=𝒟) hb isBounded_ball one_le_two rfl).memMetric one_le_two
  have hm' : IsDirMinimizing 𝒟 (fun x => dlsJoin hsum (g x) (u x)) := by
    apply hm.congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact Subtype.ext (hv x hx).symm
  exact (hm'.of_join (IsDLSLipschitzDomain.ball (n:=1) _ _) isBounded_ball hg hu).1

/-- Each pair of distinct entries of a minimizing expansion minimizes on its own. -/
theorem dls_monomial_pair_minimizing (hP : 0 < P) (hm : IsDirMinimizing 𝒟 F)
    (hs : s + l.length * P = Q) (h : ∀ A ∈ l, IsDirMinimizing 𝒟 (dlsMonomial P k A))
    (he : ∀ x ∈ 𝔹, Multiset.replicate s 0 +
      (l.map fun A => (dlsMonomial P k A x).val).sum = (F x).val)
    (hA : A ∈ l) (hB : B ∈ l) (hne : A ≠ B) :
    IsDirMinimizing 𝒟 (fun x => dlsJoin rfl (dlsMonomial P k A x) (dlsMonomial P k B x)) := by
  classical
  have p := List.perm_cons_erase hA
  have hB' := (List.mem_cons.mp (p.mem_iff.mp hB)).resolve_left hne.symm
  have p' := p.trans ((List.perm_cons_erase hB').cons A)
  apply first_pair (s:=s) (l:=(l.erase A).erase B) hP hm
  · rw [← p'.length_eq,hs]
  · exact fun C hC => h C (p'.mem_iff.mpr hC)
  · intro x hx
    rw [← (p'.map _).sum_eq,he _ hx]

/-- Different monomial summands have disjoint supports everywhere except at 0. -/
theorem dls_monomial_disjoint [NeZero n] (hP : 0 < P) (hk : 0 < k) (hm : IsDirMinimizing 𝒟 F)
    (hs : s + l.length * P = Q) (h : ∀ A ∈ l, IsDirMinimizing 𝒟 (dlsMonomial P k A))
    (he : ∀ x ∈ 𝔹, Multiset.replicate s 0 +
      (l.map fun A => (dlsMonomial P k A x).val).sum = (F x).val)
    (hA : A ∈ l) (hB : B ∈ l) (hne : dlsMonomial P k A ≠ dlsMonomial P k B)
    {x : Source 2} (hx : x ≠ 0) : ∀ a ∈ dlsMonomial P k A x, a ∉ dlsMonomial P k B x := by
  have hpair := dls_monomial_pair_minimizing hP hm hs h he hA hB
    (fun hv => hne (congrArg (dlsMonomial P k) hv))
  exact fun _ ha hb => hne (dls_pair_unique hP hk hpair hx ha hb)

theorem dlsMonomial_one (k : ℕ) (A : ℂ →L[ℝ] Source n) (x : Source 2) :
    dlsMonomial 1 k A x = Sym.replicate 1 (A (dlsPlane.symm x ^ k)) := by
  rw [dlsMonomial,Function.comp_apply,rollDisk_one]

private theorem zero_monomial (k : ℕ) :
    dlsMonomial 1 k (0 : ℂ →L[ℝ] Source n) = fun _ => Sym.replicate 1 0 :=
  funext fun x => dlsMonomial_one k _ x

/-- An additional zero sheet prevents an integral-degree nonzero summand
from having a kernel. Test minimality on that pair alone. -/
theorem dls_monomial_injective_of_zero_sheet [NeZero n] (hk : 0 < k)
    (hm : IsDirMinimizing 𝒟 F) (hs : s + l.length * 1 = Q)
    (h : ∀ A ∈ l, IsDirMinimizing 𝒟 (dlsMonomial 1 k A))
    (he : ∀ x ∈ 𝔹, Multiset.replicate s 0 +
      (l.map fun A => (dlsMonomial 1 k A x).val).sum = (F x).val)
    (hs' : 0 < s) (hA : A ∈ l) (hne : A ≠ 0) : Function.Injective A := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs'.ne'
  have hpair : IsDirMinimizing 𝒟 (fun x => dlsJoin rfl
      (dlsMonomial 1 k A x) (dlsMonomial 1 k 0 x)) := by
    apply dls_monomial_pair_minimizing (s:=t) (l:=0::l) one_pos hm _ _ _
      (List.mem_cons_of_mem _ hA) List.mem_cons_self hne
    · simp only [List.length_cons,mul_one] at hs ⊢
      omega
    · intro B hB
      rcases List.mem_cons.mp hB with rfl|hb
      · rw [zero_monomial]
        exact dls_constant_minimizing isBounded_ball _
      exact h B hb
    · intro x hx
      rw [← he x hx,List.map_cons,List.sum_cons,zero_monomial,
        Sym.val_replicate,Nat.succ_eq_add_one,Multiset.replicate_add,add_assoc]
  intro u w hu
  by_contra hne'
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (u-w) (show 0 < 2*k by positivity)
  have hz' : z ≠ 0 := by
    intro hz'
    rw [hz',zero_pow (show 2*k ≠ 0 by positivity)] at hz
    exact hne' (sub_eq_zero.mp hz.symm)
  exact hne (dls_pair_coincidence one_pos hk hpair hz'
    (by rw [hz,map_sub,hu,sub_self,zero_apply]))

end LeanGeometry.QValued
