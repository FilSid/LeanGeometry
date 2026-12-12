module

public import LeanGeometry.GMT.QValued.DLSBranchAngular

/-! # The reduced degree and simultaneous monomial decomposition

DLS Proposition 5.1 (a) and the expansion in (5.2). Initially the sum is
written as a list with repetitions, over a common covering exponent.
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

variable {P k : ℕ} {F : Source 2 → Sym (Source n) Q}

private theorem degree_unique {j : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (hk : k.Coprime P) (hj : j.Coprime Q) (he : k / (P:ℝ) = j / (Q:ℝ)) :
    P = Q ∧ k = j := by
  have h : k * Q = j * P := by
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp he
  have he' : P = Q := Nat.dvd_antisymm
    (hk.symm.dvd_of_dvd_mul_left (h.symm ▸ dvd_mul_left _ _))
    (hj.symm.dvd_of_dvd_mul_left (h ▸ dvd_mul_left _ _))
  subst Q
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right hP h⟩

variable [NeZero n]

/-- A nontrivial minimizing cone contains a nonzero irreducible piece.
Its reduced degree has denominator at most the total multiplicity. -/
theorem dls_cone_rational (hα : 0 < α) (hQ : 0 < Q)
    (hf : IsCircleSobolev 2 f) (hm : IsDirMinimizing 𝒟 (dlsAngularCone α f))
    (hn : ∃ x, dlsAngularCone α f x ≠ Sym.replicate Q 0) :
    ∃ k P : ℕ, 0 < k ∧ 0 < P ∧ P ≤ Q ∧ k.Coprime P ∧ α = k / (P:ℝ) := by
  induction Q using Nat.strong_induction_on with
  | ind Q ih =>
    by_cases hr : IsCircleReducible 2 f
    · obtain ⟨K,L,hK,hL,he,g,k,hg,hk,hu⟩ := hr
      obtain ⟨hmg,hmk⟩ := dls_minimizing_cone_split hα hm hK hL he hg hk hu
      by_cases hgn : ∃ x, dlsAngularCone α g x ≠ Sym.replicate K 0
      · obtain ⟨j,P,hj,hP,hP',hh⟩ := ih K (by omega) hK hg hmg hgn
        exact ⟨j,P,hj,hP,by omega,hh⟩
      have hkn : ∃ x, dlsAngularCone α k x ≠ Sym.replicate L 0 := by
        obtain ⟨x,hx⟩ := hn
        push Not at hgn
        refine ⟨x,fun h => hx ?_⟩
        apply Subtype.ext
        rw [dlsAngularCone_join he hu]
        simp only [dlsJoin_val,hgn x,h,Sym.val_replicate,← Multiset.replicate_add,he]
      obtain ⟨j,P,hj,hP,hP',hh⟩ := ih L (by omega) hL hk hmk hkn
      exact ⟨j,P,hj,hP,by omega,hh⟩
    obtain ⟨k,hk,hk',hco,_⟩ := IsCircleIrreducible.monomial ⟨hQ,hf,hr⟩ hα hm hn
    exact ⟨k,Q,hk,hQ,le_rfl,hco,hk'⟩

/-- Monomial expansion at fixed reduced degree. The individually minimizing
summands are kept as separate entries, including repeated summands. -/
theorem dls_cone_expansion (hα : 0 < α) (hP : 0 < P) (hco : k.Coprime P)
    (heα : α = k / (P:ℝ)) (hQ : 0 < Q) (hf : IsCircleSobolev 2 f)
    (hm : IsDirMinimizing 𝒟 (dlsAngularCone α f)) :
    ∃ (s : ℕ) (l : List (ℂ →L[ℝ] Source n)), s + l.length * P = Q ∧
      (∀ A ∈ l, A ≠ 0 ∧ (1 < P → Function.Injective A) ∧
        IsDirMinimizing 𝒟 (dlsMonomial P k A)) ∧
      ∀ x, Multiset.replicate s 0 + (l.map fun A => (dlsMonomial P k A x).val).sum =
        (dlsAngularCone α f x).val := by
  induction Q using Nat.strong_induction_on with
  | ind Q ih =>
    by_cases hn : ∃ x, dlsAngularCone α f x ≠ Sym.replicate Q 0
    case neg =>
      push Not at hn
      exact ⟨Q,[],by simp,by simp,fun x => by simp [hn x]; rfl⟩
    by_cases hr : IsCircleReducible 2 f
    · obtain ⟨K,L,hK,hL,he,g,h,hg,hh,hu⟩ := hr
      obtain ⟨hmg,hmh⟩ := dls_minimizing_cone_split hα hm hK hL he hg hh hu
      obtain ⟨s,l,hc,hl,hel⟩ := ih K (by omega) hK hg hmg
      obtain ⟨t,u,hd,hv,hev⟩ := ih L (by omega) hL hh hmh
      refine ⟨s+t,l++u,?_,fun A hA => (List.mem_append.mp hA).elim (hl A) (hv A),?_⟩
      · rw [List.length_append,add_mul]
        omega
      · intro x
        rw [List.map_append,List.sum_append,Multiset.replicate_add,dlsAngularCone_join he hu]
        rw [dlsJoin_val,← hel,← hev]
        ac_rfl
    obtain ⟨j,_,hj,hj',A,hA,hi,he⟩ := IsCircleIrreducible.monomial ⟨hQ,hf,hr⟩ hα hm hn
    obtain ⟨rfl,rfl⟩ := degree_unique hP hQ hco hj' (heα.symm.trans hj)
    refine ⟨0,[A],by simp,?_,fun x => by simp [he]⟩
    simp only [List.mem_singleton,forall_eq]
    exact ⟨hA,hi,he ▸ hm⟩

variable [NeZero Q]

/-- DLS Proposition 5.1 (a), without the centering hypothesis. -/
theorem dls_proposition_5_1_a (hα : 0 < α) (hc : ContinuousOn F 𝔹)
    (hh : IsDLSHomogeneous F 0 1 α) (hm : IsDirMinimizing 𝒟 F)
    (hn : ∃ x ∈ 𝔹, F x ≠ Sym.replicate Q 0) :
    ∃ k P : ℕ, 0 < k ∧ 0 < P ∧ P ≤ Q ∧ k.Coprime P ∧ α = k / (P:ℝ) := by
  obtain ⟨f,hf,he,hf'⟩ := hh.exists_cone hα hc hm
  obtain ⟨x,hx,hx'⟩ := hn
  exact dls_cone_rational hα (NeZero.pos Q) hf hf' ⟨x,by rwa [← he hx]⟩

/-- Simultaneous expansion of a homogeneous minimizer on the open disk. -/
theorem dls_monomial_expansion (hα : 0 < α) (hc : ContinuousOn F 𝔹)
    (hh : IsDLSHomogeneous F 0 1 α) (hm : IsDirMinimizing 𝒟 F)
    (hn : ∃ x ∈ 𝔹, F x ≠ Sym.replicate Q 0) :
    ∃ (k P s : ℕ) (l : List (ℂ →L[ℝ] Source n)), 0 < k ∧ 0 < P ∧ k.Coprime P ∧
      α = k / (P:ℝ) ∧ l ≠ [] ∧ s + l.length * P = Q ∧
      (∀ A ∈ l, A ≠ 0 ∧ (1 < P → Function.Injective A) ∧
        IsDirMinimizing 𝒟 (dlsMonomial P k A)) ∧
      ∀ x ∈ 𝔹, Multiset.replicate s 0 + (l.map fun A => (dlsMonomial P k A x).val).sum =
        (F x).val := by
  obtain ⟨k,P,hk,hP,_,hco,hk'⟩ := dls_proposition_5_1_a hα hc hh hm hn
  obtain ⟨f,hf,he,hf'⟩ := hh.exists_cone hα hc hm
  obtain ⟨s,l,hs,hl,hexp⟩ := dls_cone_expansion hα hP hco hk' (NeZero.pos Q) hf hf'
  refine ⟨k,P,s,l,hk,hP,hco,hk',?_,hs,hl,fun x hx =>
    (hexp x).trans (congrArg Subtype.val (he hx).symm)⟩
  rintro rfl
  obtain ⟨x,hx,hx'⟩ := hn
  apply hx'
  apply Subtype.ext
  simp at hs
  rw [he hx,← hexp]
  simp [hs]
  rfl

end LeanGeometry.QValued
