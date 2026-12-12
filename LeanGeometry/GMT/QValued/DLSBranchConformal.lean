module

public import LeanGeometry.GMT.QValued.DLSBranchClassification
import LeanGeometry.GMT.QValued.DLSPlanarCollapseCenter
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Reduction of the integral-degree case to centered pairs

If each centered minimizing pair has a conformal linear coefficient,
then every coefficient of a centered integral-degree expansion is
conformal. The sum of squared distances to all sheets is computed about
the barycenter, retaining all multiplicities.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology NNReal RealInnerProductSpace
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "𝔻" => (ball (0:ℂ) 1)
local notation "𝔹" => (ball (0:Source 2) 1)
local notation "𝒟" => (dlsUnitBall (Source 2))

variable {n k P : ℕ} {A B : ℂ →L[ℝ] Source n} {v : ℂ}
variable {Q : ℕ} {α : ℝ} {F : Source 2 → Sym (Source n) Q}
    {l : List (ℂ →L[ℝ] Source n)}

/-- The exact pair problem sufficient for the remaining injectivity
conclusion of Proposition 5.1 (b). -/
@[expose] def DLSConformalPair (n : ℕ) : Prop :=
  ∀ (k : ℕ) (A : ℂ →L[ℝ] Source n), 0 < k →
    IsDirMinimizing 𝒟 (fun x => dlsJoin rfl (dlsMonomial 1 k A x)
      (dlsMonomial 1 k (-A) x)) →
    ∀ z w : ℂ, ‖z‖ = ‖w‖ → ‖A z‖ = ‖A w‖

private theorem pair_center (a b : Source n) :
    centeredSheets (dlsJoin rfl (Sym.replicate 1 a) (Sym.replicate 1 b)) =
      dlsJoin rfl (Sym.replicate 1 ((2:ℝ)⁻¹ • (a-b))) (Sym.replicate 1 (-((2:ℝ)⁻¹ • (a-b)))) := by
  let u : Fin 2 → Source n := ![a,b]
  have h : (List.ofFn u : Multiset (Source n)) =
      (dlsJoin rfl (Sym.replicate 1 a) (Sym.replicate 1 b)).val := by
    rw [dlsJoin_val,Sym.val_replicate,Sym.val_replicate,Multiset.replicate_one,
      Multiset.replicate_one,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
    rfl
  apply Subtype.ext
  rw [← centeredSheets_of_labels h,sheetBarycenter_of_labels h,dlsJoin_val,
    Sym.val_replicate,Sym.val_replicate,Multiset.replicate_one,Multiset.replicate_one]
  change (List.ofFn (fun i : Fin 2 => u i - ((1+1:ℕ):ℝ)⁻¹ • (∑ j : Fin 2, u j)) :
    Multiset (Source n)) = _
  rw [Fin.sum_univ_two,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  simp only [u,Matrix.cons_val_zero,Matrix.cons_val_one,Fin.succ_zero_eq_one,
    one_add_one_eq_two,Nat.cast_ofNat]
  rw [show a - (2:ℝ)⁻¹ • (a+b) = (2:ℝ)⁻¹ • (a-b) by module,
    show b - (2:ℝ)⁻¹ • (a+b) = -((2:ℝ)⁻¹ • (a-b)) by module]
  rfl

/-- Symmetrization of a pair of minimizing single-valued summands. -/
theorem dls_monomial_pair_centered [NeZero n]
    (hm : IsDirMinimizing 𝒟 (fun x => dlsJoin rfl (dlsMonomial 1 k A x)
      (dlsMonomial 1 k B x))) :
    let L := (2:ℝ)⁻¹ • (A-B)
    IsDirMinimizing 𝒟 (fun x => dlsJoin rfl (dlsMonomial 1 k L x)
      (dlsMonomial 1 k (-L) x)) := by
  intro L
  have h := hm.centered_ball (x:=0) (r:=1) (Subset.refl _)
  have he : centeredSheets ∘ (fun x => dlsJoin rfl (dlsMonomial 1 k A x)
      (dlsMonomial 1 k B x)) = fun x => dlsJoin rfl (dlsMonomial 1 k L x)
        (dlsMonomial 1 k (-L) x) := by
    funext x
    simp only [Function.comp_apply,dlsMonomial_one,pair_center]
    rfl
  rw [he] at h
  exact h

private theorem dist_sum (l : List (ℂ →L[ℝ] Source n)) (z : ℂ) (a : Source n) :
    (l.map (fun B => ‖a - B z‖^2)).sum =
      l.length*‖a‖^2 + (l.map (fun B => ‖B z‖^2)).sum - 2*⟪a,(l.map (fun B => B z)).sum⟫ := by
  induction l with
  | nil => simp
  | cons A l ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons,
      inner_add_right,ih]
    rw [norm_sub_sq_real]
    ring

/-- A finite centered family of linear maps is conformal when all pairwise
differences are conformal. -/
theorem dls_conformal_of_differences
    (hc : ∀ z : ℂ, (l.map (fun B => B z)).sum = 0)
    (hd : ∀ A ∈ l, ∀ B ∈ l, ∀ z w : ℂ, ‖z‖ = ‖w‖ → ‖A z - B z‖ = ‖A w - B w‖)
    (ha : A ∈ l) (z w : ℂ) (he : ‖z‖ = ‖w‖) : ‖A z‖ = ‖A w‖ := by
  have hp : 0 < (l.length:ℝ) := by exact_mod_cast List.length_pos_of_mem ha
  let S (t : ℂ) := (l.map (fun B => ‖B t‖^2)).sum
  have h (B) (hB : B ∈ l) : l.length*‖B z‖^2 + S z = l.length*‖B w‖^2 + S w := by
    have heq : l.map (fun C => ‖B z - C z‖^2) = l.map (fun C => ‖B w - C w‖^2) :=
      List.map_congr_left fun C hC => congrArg (·^2) (hd B hB C hC z w he)
    simpa only [dist_sum,hc,inner_zero_right,mul_zero,sub_zero] using congrArg List.sum heq
  have h₁ : S z ≤ S w := by
    by_contra! hh
    have hv : S z ≤ S w := List.sum_le_sum fun B hB =>
      (mul_le_mul_iff_right₀ hp).mp (by linarith [h _ hB])
    exact hh.not_ge hv
  have h₂ : S w ≤ S z := List.sum_le_sum fun B hB =>
    (mul_le_mul_iff_right₀ hp).mp (by linarith [h _ hB])
  have he' : ‖A z‖^2 = ‖A w‖^2 := mul_left_cancel₀ hp.ne' (by linarith [h A ha])
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he'


private theorem monomial_sum (s : ℕ) (k : ℕ) (l : List (ℂ →L[ℝ] Source n)) (x : Source 2) :
    (Multiset.replicate s 0 +
      (l.map fun A => (dlsMonomial 1 k A x).val).sum).sum =
      (l.map (fun A => A (dlsPlane.symm x ^ k))).sum := by
  rw [Multiset.sum_add,Multiset.sum_replicate,smul_zero,zero_add]
  induction l with
  | nil => simp
  | cons A l ih =>
    rw [List.map_cons,List.sum_cons,Multiset.sum_add,ih,List.map_cons,List.sum_cons,
      dlsMonomial_one,Sym.val_replicate,Multiset.sum_replicate,one_smul]

private theorem center_sum [NeZero Q] {s : ℕ}
    (hk : 0 < k) (hz : ∀ x ∈ 𝔹, sheetBarycenter (F x) = 0)
    (he : ∀ x ∈ 𝔹, Multiset.replicate s 0 +
      (l.map fun A => (dlsMonomial 1 k A x).val).sum = (F x).val) (z : ℂ) :
    (l.map (fun A => A z)).sum = 0 := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq z hk
  let r := (1 + ‖u‖)⁻¹
  have hr : 0 < r := by unfold r; positivity
  let x := dlsPlane (r • u)
  have hx : x ∈ 𝔹 := by
    unfold x
    rw [mem_ball,dist_zero_right,dlsPlane.norm_map,norm_smul,Real.norm_eq_abs,
      abs_of_pos hr]
    exact (inv_mul_lt_iff₀ (by positivity : 0 < 1+‖u‖)).mpr (by linarith)
  have h : (F x).val.sum = 0 := by
    rw [← ofFn_sheets (F x),Multiset.sum_coe,List.sum_ofFn]
    have hb := hz x hx
    unfold sheetBarycenter at hb
    exact (smul_eq_zero.mp hb).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne Q)))
  have hy : dlsPlane.symm x ^ k = (r^k) • z := by
    unfold x
    rw [dlsPlane.symm_apply_apply,Complex.real_smul,Complex.real_smul,
      Complex.ofReal_pow,mul_pow,hu]
  rw [← he x hx,monomial_sum,hy] at h
  have he' : (l.map fun A => A ((r^k) • z)).sum = (r^k) • (l.map fun A => A z).sum := by
    simp only [map_smul]
    clear h he
    induction l with
    | nil => simp
    | cons A l ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,smul_add]
      rw [ih]
  rw [he'] at h
  exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ hr.ne')

theorem dls_monomial_injective_of_conformal_pair [NeZero n] [NeZero Q] {s : ℕ}
    (hconf : DLSConformalPair n) (hk : 0 < k)
    (hm : IsDirMinimizing 𝒟 F) (hs : s + l.length * 1 = Q)
    (h : ∀ A ∈ l, IsDirMinimizing 𝒟 (dlsMonomial 1 k A))
    (he : ∀ x ∈ 𝔹, Multiset.replicate s 0 +
      (l.map fun A => (dlsMonomial 1 k A x).val).sum = (F x).val)
    (hz : ∀ x ∈ 𝔹, sheetBarycenter (F x) = 0) (hA : A ∈ l) (hne : A ≠ 0) :
    Function.Injective A := by
  have hd (U) (hU : U ∈ l) (W) (hW : W ∈ l) (z w : ℂ) (he' : ‖z‖ = ‖w‖) :
      ‖U z - W z‖ = ‖U w - W w‖ := by
    by_cases hu : U = W
    · simp [hu]
    have hpair := dls_monomial_pair_minimizing one_pos hm hs h he hU hW hu
    have ht := hconf k _ hk (dls_monomial_pair_centered hpair) z w he'
    change ‖(2:ℝ)⁻¹ • (U z-W z)‖ = ‖(2:ℝ)⁻¹ • (U w-W w)‖ at ht
    rw [norm_smul,norm_smul] at ht
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (by norm_num) : ‖(2:ℝ)⁻¹‖ ≠ 0) ht
  have hc := dls_conformal_of_differences (center_sum hk hz he) hd hA
  intro z w he'
  by_contra hn
  have hn' := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  apply hne
  ext y
  let t := ‖y‖/‖z-w‖
  have ht : ‖t • (z-w)‖ = ‖y‖ := by
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hn'.le),
      div_mul_cancel₀ _ hn'.ne']
  have hy := hc _ _ ht
  rw [map_smul,map_sub,he',sub_self,smul_zero,norm_zero] at hy
  rw [norm_eq_zero.mp hy.symm,zero_apply]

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

/-- Proposition 5.1 reduced to the conformality of centered homogeneous pairs. -/
theorem dls_proposition_5_1_of_conformal [NeZero n] [NeZero Q] (hconf : DLSConformalPair n)
    (hα : 0 < α)
    (hc : ContinuousOn F 𝔹) (hh : IsDLSHomogeneous F 0 1 α) (hm : IsDirMinimizing 𝒟 F)
    (hz : ∀ x ∈ 𝔹, sheetBarycenter (F x) = 0)
    (hn : ∃ x ∈ 𝔹, F x ≠ Sym.replicate Q 0) :
    ∃ k P s S m, DLSMonomialExpansion F α k P s S m ∧
      (P = 1 → 2 ≤ S.card ∨ 0 < s) ∧
      ∀ g ∈ S, ∃ A : ℂ →L[ℝ] Source n, Function.Injective A ∧ g = dlsMonomial P k A := by
  classical
  obtain ⟨k,P,s,l,hk,hP,hco,hdeg,hl,hs,hA,he⟩ := dls_monomial_expansion hα hc hh hm hn
  let t := l.map (dlsMonomial P k)
  have hv (g) (hg : g ∈ t.toFinset) : ∃ A ∈ l, dlsMonomial P k A = g :=
    List.mem_map.mp (List.mem_toFinset.mp hg)
  have hmin := fun A h => (hA A h).2.2
  have hi (A) (h : A ∈ l) : Function.Injective A := by
    rcases (show 1 ≤ P from hP).eq_or_lt with rfl|hP'
    · exact dls_monomial_injective_of_conformal_pair hconf hk hm hs hmin he hz h (hA A h).1
    exact (hA A h).2.1 hP'
  have hexp : DLSMonomialExpansion F α k P s t.toFinset (fun g => t.count g) := by
    refine ⟨hk,hP,hco,hdeg,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [t,Finset.nonempty_iff_ne_empty] using hl
    · exact fun _ hg => List.count_pos_iff.mpr (List.mem_toFinset.mp hg)
    · rw [List.sum_toFinset_count_eq_length,List.length_map,hs]
    · intro g hg
      obtain ⟨A,h,rfl⟩ := hv g hg
      exact ⟨A,(hA A h).1,rfl,fun _ => hi A h⟩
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
  refine ⟨k,P,s,_,_,hexp,hexp.two_or_zero hz hn,fun g hg => ?_⟩
  obtain ⟨A,h,rfl⟩ := hv g hg
  exact ⟨A,hi A h,rfl⟩

end LeanGeometry.QValued
