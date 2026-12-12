module

public import LeanGeometry.GMT.QValued.DLSBranchDisjoint
public import LeanGeometry.GMT.QValued.DLSIntervalRigidity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The grouped expansion and separation of planar homogeneous minimizers

DLS Proposition 5.1. Equal functions, not equal choices of lifts, are
grouped together. In the integral-degree case the argument from
irreducibility alone gives no injectivity. We record separately the cases
in which a zero sheet or the centering assumption gives this conclusion.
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
variable {Q s : ℕ} {α : ℝ} {F : Source 2 → Sym (Source n) Q}
    {S : Finset (Source 2 → Sym (Source n) P)}
    {m : (Source 2 → Sym (Source n) P) → ℕ}

private theorem group_count {X Y : Type*} [DecidableEq X] [AddCommMonoid Y]
    (l : List X) (g : X → Y) :
    ∑ a ∈ l.toFinset, l.count a • g a = (l.map g).sum := by
  let φ : Multiset X →+ Y :=
    ⟨⟨fun u => (u.map g).sum,by simp⟩,fun u v => by simp⟩
  have h := congrArg φ (Multiset.toFinset_sum_count_nsmul_eq (l : Multiset X))
  rw [map_sum] at h
  simp only [map_nsmul,List.toFinset_coe,Multiset.coe_count] at h
  change ∑ a ∈ l.toFinset, l.count a • (({a} : Multiset X).map g).sum =
    ((l : Multiset X).map g).sum at h
  simpa using h

/-- A common reduced degree, zero multiplicity, and finite set of pairwise
separated monomials with their positive integer multiplicities. -/
structure DLSMonomialExpansion (F : Source 2 → Sym (Source n) Q)
    (α : ℝ) (k P s : ℕ) (S : Finset (Source 2 → Sym (Source n) P))
    (m : (Source 2 → Sym (Source n) P) → ℕ) : Prop where
  numerator : 0 < k
  denominator : 0 < P
  coprime : k.Coprime P
  degree : α = k / (P:ℝ)
  nonempty : S.Nonempty
  positive : ∀ g ∈ S, 0 < m g
  count : s + (∑ g ∈ S, m g) * P = Q
  monomial : ∀ g ∈ S, ∃ A : ℂ →L[ℝ] Source n, A ≠ 0 ∧ g = dlsMonomial P k A ∧
    ((1 < P ∨ 0 < s) → Function.Injective A)
  minimizing : ∀ g ∈ S, IsDirMinimizing 𝒟 g
  expansion : ∀ x ∈ 𝔹, (F x).val = Multiset.replicate s 0 + ∑ g ∈ S, m g • (g x).val
  disjoint : ∀ g ∈ S, ∀ h ∈ S, g ≠ h → ∀ x : Source 2, x ≠ 0 →
    ∀ a ∈ g x, a ∉ h x

/-- The expansion (5.2) and disjointness in Proposition 5.1 (c).
These conclusions hold even without centering. -/
theorem dls_proposition_5_1_expansion [NeZero n] [NeZero Q] (hα : 0 < α)
    (hc : ContinuousOn F 𝔹) (hh : IsDLSHomogeneous F 0 1 α) (hm : IsDirMinimizing 𝒟 F)
    (hn : ∃ x ∈ 𝔹, F x ≠ Sym.replicate Q 0) :
    ∃ k P s S m, DLSMonomialExpansion F α k P s S m := by
  classical
  obtain ⟨k,P,s,l,hk,hP,hco,hdeg,hl,hs,hA,he⟩ := dls_monomial_expansion hα hc hh hm hn
  let t := l.map (dlsMonomial P k)
  have hv (g) (hg : g ∈ t.toFinset) : ∃ A ∈ l, dlsMonomial P k A = g :=
    List.mem_map.mp (List.mem_toFinset.mp hg)
  have hmin := fun A h => (hA A h).2.2
  refine ⟨k,P,s,t.toFinset,fun g => t.count g,hk,hP,hco,hdeg,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [t,Finset.nonempty_iff_ne_empty] using hl
  · exact fun _ hg => List.count_pos_iff.mpr (List.mem_toFinset.mp hg)
  · rw [List.sum_toFinset_count_eq_length,List.length_map,hs]
  · intro g hg
    obtain ⟨A,h,rfl⟩ := hv g hg
    refine ⟨A,(hA A h).1,rfl,?_⟩
    rintro (hp|hp)
    · exact (hA A h).2.1 hp
    rcases (show 1 ≤ P from hP).eq_or_lt with rfl|hP'
    · exact dls_monomial_injective_of_zero_sheet hk hm hs hmin he hp h (hA A h).1
    exact (hA A h).2.1 hP'
  · intro g hg
    obtain ⟨A,h,rfl⟩ := hv g hg
    exact hmin _ h
  · intro x hx
    rw [group_count t (fun g => (g x).val)]
    simpa only [t,List.map_map,Function.comp_def] using (he x hx).symm
  · intro g hg h hu hne x hx
    obtain ⟨A,ha,rfl⟩ := hv g hg
    obtain ⟨B,hb,rfl⟩ := hv h hu
    exact dls_monomial_disjoint hP hk hm hs hmin he ha hb hne hx

/-- The alternative for integral degree in Proposition 5.1 (b). -/
theorem DLSMonomialExpansion.two_or_zero [NeZero Q] (h : DLSMonomialExpansion F α k P s S m)
    (hz : ∀ x ∈ 𝔹, sheetBarycenter (F x) = 0)
    (hn : ∃ x ∈ 𝔹, F x ≠ Sym.replicate Q 0) (hP : P = 1) :
    2 ≤ S.card ∨ 0 < s := by
  subst P
  by_contra! hp
  have hs := Nat.eq_zero_of_le_zero hp.2
  have hS : 0 < S.card := Finset.card_pos.mpr h.nonempty
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
  have hc := h.count
  rw [hs,hg,Finset.sum_singleton,zero_add,mul_one] at hc
  obtain ⟨x,hx,hx'⟩ := hn
  have he := h.expansion x hx
  rw [hs,hg,Finset.sum_singleton,Multiset.replicate_zero,zero_add,hc,
    ← dls_singleton_eq (g x),Sym.val_replicate,Multiset.replicate_one,
    Multiset.nsmul_singleton] at he
  have he' : F x = Sym.replicate Q (sheets (g x) 0) := Subtype.ext he
  have hz' := hz x hx
  rw [he',sheetBarycenter_replicate] at hz'
  exact hx' (by rw [he',hz'])

private theorem sum_zero [NeZero Q] (T : Sym (Source n) Q) (h : sheetBarycenter T = 0) :
    T.val.sum = 0 := by
  rw [← ofFn_sheets T,Multiset.sum_coe,List.sum_ofFn]
  unfold sheetBarycenter at h
  exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne Q)))

private theorem kernel_point (hk : 0 < k) (hA : ¬ Function.Injective A) :
    ∃ x ∈ 𝔹, x ≠ 0 ∧ dlsMonomial 1 k A x = Sym.replicate 1 0 := by
  obtain ⟨z,w,he,hne⟩ := Function.not_injective_iff.mp hA
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (z-w) hk
  have hu' : u ≠ 0 := by
    intro he'
    rw [he',zero_pow hk.ne'] at hu
    exact hne (sub_eq_zero.mp hu.symm)
  let r := (1 + ‖u‖)⁻¹
  have hr : 0 < r := by unfold r; positivity
  refine ⟨dlsPlane (r • u),?_,(map_ne_zero_iff _ dlsPlane.injective).mpr
    (smul_ne_zero hr.ne' hu'),?_⟩
  · rw [mem_ball,dist_zero_right,dlsPlane.norm_map,norm_smul,Real.norm_eq_abs,
      abs_of_pos hr]
    exact (inv_mul_lt_iff₀ (by positivity : 0 < 1+‖u‖)).mpr (by linarith)
  · rw [dlsMonomial_one,dlsPlane.symm_apply_apply,
      show (r • u)^k = (r^k) • u^k by
        rw [Complex.real_smul,Complex.real_smul,Complex.ofReal_pow,mul_pow],
      map_smul,hu,map_sub,he,sub_self,smul_zero]

/-- In the centered case with exactly two components, either component
vanishing forces the other to vanish as well, contradicting separation. -/
theorem DLSMonomialExpansion.injective_two [NeZero Q]
    {S : Finset (Source 2 → Sym (Source n) 1)} {m : (Source 2 → Sym (Source n) 1) → ℕ}
    (h : DLSMonomialExpansion F α k 1 s S m) (hz : ∀ x ∈ 𝔹, sheetBarycenter (F x) = 0)
    (hS : S.card = 2) (ha : dlsMonomial 1 k A ∈ S) : Function.Injective A := by
  classical
  let g := dlsMonomial 1 k A
  obtain ⟨u,w,hn,rfl⟩ := Finset.card_eq_two.mp hS
  obtain ⟨b,hb,he⟩ : ∃ b, g ≠ b ∧ ({u,w} : Finset _) = {g,b} := by
    rcases Finset.mem_insert.mp ha with h'|h'
    · exact ⟨w,by rw [show g = u from h']; exact hn,by rw [show g = u from h']⟩
    · have hu : g = w := Finset.mem_singleton.mp h'
      exact ⟨u,hu.symm ▸ hn.symm,by rw [hu,Finset.pair_comm]⟩
  rw [he] at h ha
  have hb' : b ∈ ({g,b} : Finset _) := by simp
  by_contra hnA
  obtain ⟨x,hx,hx',h₀⟩ := kernel_point h.numerator hnA
  have hsum := sum_zero (F x) (hz x hx)
  have h₀' : g x = Sym.replicate 1 0 := h₀
  let y := sheets (b x) 0
  have hy : b x = Sym.replicate 1 y := (dls_singleton_eq _).symm
  rw [h.expansion x hx,Finset.sum_pair hb,h₀',hy,Sym.val_replicate,Sym.val_replicate,
    Multiset.sum_add,Multiset.sum_add,Multiset.sum_nsmul,Multiset.sum_nsmul,
    Multiset.sum_replicate,Multiset.sum_replicate,Multiset.sum_replicate] at hsum
  simp only [smul_zero,zero_add,one_smul] at hsum
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hsum
  have hy' : y = 0 := (smul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr (h.positive _ hb').ne')
  exact h.disjoint g ha b hb' hb x hx' 0 (by simp [h₀']) (by simp [hy,hy'])

/-- The centered classification. The injectivity conclusion here excludes
only the integral-degree case with at least three distinct summands and no
zero sheet. -/
theorem dls_proposition_5_1_centered [NeZero n] [NeZero Q] (hα : 0 < α)
    (hc : ContinuousOn F 𝔹) (hh : IsDLSHomogeneous F 0 1 α) (hm : IsDirMinimizing 𝒟 F)
    (hn : ∃ x ∈ 𝔹, F x ≠ Sym.replicate Q 0) (hz : ∀ x ∈ 𝔹, sheetBarycenter (F x) = 0) :
    ∃ k P s S m, DLSMonomialExpansion F α k P s S m ∧ (P = 1 → 2 ≤ S.card ∨ 0 < s) ∧
      ∀ g ∈ S, ∃ A : ℂ →L[ℝ] Source n, A ≠ 0 ∧ g = dlsMonomial P k A ∧
        ((1 < P ∨ 0 < s ∨ S.card ≤ 2) → Function.Injective A) := by
  obtain ⟨k,P,s,S,m,h⟩ := dls_proposition_5_1_expansion hα hc hh hm hn
  refine ⟨k,P,s,S,m,h,h.two_or_zero hz hn,fun g hg => ?_⟩
  obtain ⟨A,hA,rfl,hi⟩ := h.monomial g hg
  refine ⟨A,hA,rfl,?_⟩
  rintro (hP|hs|hc')
  · exact hi (.inl hP)
  · exact hi (.inr hs)
  by_cases hp : 1 < P
  · exact hi (.inl hp)
  have hP := h.denominator
  have hp' : P = 1 := by omega
  subst P
  rcases h.two_or_zero hz hn rfl with hS|hs
  · exact h.injective_two hz (by omega) hg
  exact hi (.inr hs)

end LeanGeometry.QValued
