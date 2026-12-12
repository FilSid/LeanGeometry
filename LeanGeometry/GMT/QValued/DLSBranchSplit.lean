module

public import LeanGeometry.GMT.QValued.DLSBranchClassification
public import LeanGeometry.GMT.QValued.DLSRollReverse
import LeanGeometry.GMT.QValued.DLSJoin
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The two alternatives for the boundary of a planar tangent map

At radius one half either a separated decomposition is available, or the
map is a single primitive orbit with fixed multiplicity on each sheet.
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

local notation "X" => Source 2
local notation "Γ" => sphere (0:X) (1/2)
local notation "Σ₁" => sphere (0:X) 1

variable {n k P Q s : ℕ} {α : ℝ} {F : X → Sym (Source n) Q}
    {S : Finset (X → Sym (Source n) P)}
    {m : (X → Sym (Source n) P) → ℕ}
local notation "Y" => Source n

theorem dlsMonomial_continuousOn (hP : 0 < P) (k : ℕ) (A : ℂ →L[ℝ] Y) :
    ContinuousOn (dlsMonomial P k A) (closedBall 0 1) := by
  let p : closedBall (0:ℂ) 1 → closedBall (0:X) 1 := fun z => ⟨dlsPlane (z.val^P),by
    have hz := z.property
    rw [mem_closedBall,dist_zero_right] at hz
    rw [mem_closedBall,dist_zero_right,dlsPlane.norm_map,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz⟩
  have hp : Continuous p := by unfold p; fun_prop
  have hs : Function.Surjective p := by
    rintro ⟨x,hx⟩
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (dlsPlane.symm x) hP
    have hz' : z ∈ closedBall (0:ℂ) 1 := by
      rw [mem_closedBall,dist_zero_right]
      rw [mem_closedBall,dist_zero_right,← dlsPlane.symm.norm_map x,← hz,norm_pow] at hx
      exact le_of_not_gt fun h => (one_lt_pow₀ h hP.ne').not_ge hx
    refine ⟨⟨z,hz'⟩,Subtype.ext ?_⟩
    exact (congrArg dlsPlane hz).trans (dlsPlane.apply_symm_apply x)
  rw [continuousOn_iff_continuous_domRestrict,(hp.isClosedMap.isQuotientMap hp hs).continuous_iff]
  have hu : Continuous (fun z : closedBall (0:ℂ) 1 =>
      fun i : Fin P => A ((dlsRootOrbit z.val i)^k)) := by
    unfold dlsRootOrbit
    fun_prop
  refine (forgetLabels_lipschitz.continuous.comp ((PiLp.continuous_toLp 2 _).comp hu)).congr ?_
  intro z
  apply Subtype.ext
  change (List.ofFn (fun i : Fin P => A ((dlsRootOrbit z.val i)^k)) : Multiset Y) =
    (rollDisk P (fun w => A (w^k)) (dlsPlane.symm (dlsPlane (z.val^P)))).val
  rw [dlsPlane.symm_apply_apply]
  exact rollDisk_labels (fun w => A (w^k)) _

private theorem join_cont {K L : ℕ} {u : X → Sym Y K} {v : X → Sym Y L}
    (hu : ContinuousOn u Γ) (hv : ContinuousOn v Γ) (h : K+L=Q) :
    ContinuousOn (fun x => dlsJoin h (u x) (v x)) Γ :=
  (dlsJoin_short h).continuous.comp_continuousOn
    ((WithLp.homeomorphProd 2 (Sym Y K) (Sym Y L)).symm.continuous.comp_continuousOn
      (hu.prodMk hv))

private theorem replicate_cont (K : ℕ) {g : X → Sym Y P} (hg : ContinuousOn g Γ) :
    ∃ u : X → Sym Y (K*P), ContinuousOn u Γ ∧ ∀ x, (u x).val = K • (g x).val := by
  induction K with
  | zero => exact ⟨fun _ => Sym.replicate (0*P) (0:Y),continuousOn_const,by
      intro x; rw [Sym.val_replicate,zero_mul,Multiset.replicate_zero,zero_smul]⟩
  | succ K ih =>
    obtain ⟨u,hu,he⟩ := ih
    have h := Nat.succ_mul K P
    refine ⟨_,join_cont hu hg h.symm,fun x => ?_⟩
    rw [dlsJoin_val,he,succ_nsmul]

private theorem sum_cont (s : ℕ) (h : ∀ g ∈ S, ContinuousOn g Γ) :
    ∃ v : X → Sym Y (s + (∑ g ∈ S, m g)*P), ContinuousOn v Γ ∧
      ∀ x, (v x).val = Multiset.replicate s 0 + ∑ g ∈ S, m g • (g x).val := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,zero_mul,add_zero]
    exact ⟨fun _ => Sym.replicate s (0:Y),continuousOn_const,by
      intro x; rw [Sym.val_replicate,Finset.sum_empty,add_zero]⟩
  | @insert g S hg ih =>
    obtain ⟨v,hv,he⟩ := ih (fun t ht => h t (Finset.mem_insert_of_mem ht))
    obtain ⟨u,hu,he'⟩ := replicate_cont (m g) (h g (Finset.mem_insert_self _ _))
    have e : s + (∑ g ∈ S, m g)*P + m g*P = s + (∑ g ∈ insert g S, m g)*P := by
      rw [Finset.sum_insert hg]; ring
    refine ⟨_,join_cont hv hu e,fun x => ?_⟩
    rw [dlsJoin_val,he,he',Finset.sum_insert hg]
    ac_rfl


private theorem split_many (h : DLSMonomialExpansion F α k P s S m)
    (h' : 2 ≤ S.card ∨ 0 < s) : ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ K+L=Q ∧
      ∃ (U : X → Sym Y K) (V : X → Sym Y L),
        ContinuousOn U Γ ∧ ContinuousOn V Γ ∧
        (∀ x ∈ Γ, (U x).val + (V x).val = (F x).val) ∧
        ∀ x ∈ Γ, ∀ a ∈ U x, a ∉ V x := by
  classical
  obtain ⟨g,hg⟩ := h.nonempty
  have hp := h.denominator
  have hu (j) (hj : j ∈ S) : ContinuousOn j Γ := by
    obtain ⟨A,_,rfl,_⟩ := h.monomial j hj
    exact (dlsMonomial_continuousOn hp k A).mono
      (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  obtain ⟨U,hU,eu⟩ := replicate_cont (m g) (hu g hg)
  obtain ⟨V,hV,ev⟩ := sum_cont (m:=m) (S:=S.erase g) s
    (fun j hj => hu j (Finset.mem_of_mem_erase hj))
  refine ⟨_,_,Nat.mul_pos (h.positive g hg) hp,?_,?_,U,V,hU,hV,?_,?_⟩
  · rcases h' with h2|hs
    · have he : (S.erase g).Nonempty := (Finset.erase_nonempty hg).mpr
        (Finset.one_lt_card_iff_nontrivial.mp h2)
      exact Nat.add_pos_right _ (Nat.mul_pos (Finset.sum_pos
        (fun i hi => h.positive i (Finset.mem_of_mem_erase hi)) he) hp)
    exact Nat.add_pos_left hs _
  · rw [← h.count,← Finset.add_sum_erase S m hg,add_mul]
    ac_rfl
  · intro x hx
    have hx' : x ∈ 𝔹 := mem_ball.mpr ((mem_sphere.mp hx).trans_lt (by norm_num))
    rw [eu,ev,h.expansion x hx',← Finset.add_sum_erase S _ hg]
    ac_rfl
  intro x hx a ha ha'
  change a ∈ (U x).val at ha
  change a ∈ (V x).val at ha'
  rw [eu,Multiset.mem_nsmul] at ha
  rw [ev,Multiset.mem_add] at ha'
  have hx' : x ≠ 0 := by
    intro hz
    rw [mem_sphere,hz,dist_self] at hx
    norm_num at hx
  rcases ha' with hh|hh
  · obtain ⟨hs,rfl⟩ := Multiset.mem_replicate.mp hh
    obtain ⟨A,_,rfl,hi⟩ := h.monomial g hg
    obtain ⟨z,hz,hz'⟩ := (dlsMonomial_mem_iff hp x 0).mp ha.2
    have hz₀ : z ≠ 0 := fun he => hx' (dlsPlane.symm.injective (by
      rw [← hz,he,zero_pow hp.ne',map_zero]))
    exact (pow_ne_zero k hz₀) (hi (.inr (Nat.pos_of_ne_zero hs)) (hz'.trans (map_zero A).symm))
  obtain ⟨j,hj,ha'⟩ := Multiset.mem_sum.mp hh
  exact h.disjoint g hg j (Finset.mem_of_mem_erase hj)
    (Finset.ne_of_mem_erase hj).symm x hx' a ha.2 (Multiset.mem_nsmul.mp ha').2

private theorem replicated_labels (u : Fin P → Y) (K : ℕ) :
    K • (List.ofFn u : Multiset Y) = ∑ i : Fin P, Multiset.replicate K (u i) := by
  have hh := Multiset.sum_map_singleton (List.ofFn u : Multiset Y)
  rw [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn] at hh
  rw [← hh,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => Multiset.nsmul_singleton _ _


private theorem split_one {g : X → Sym Y P} [DecidableEq (X → Sym Y P)]
    (h : DLSMonomialExpansion F α k P 0 {g} m) (hP : 1 < P) :
    ∃ P K : ℕ, 1 < P ∧ 0 < K ∧ P*K=Q ∧
      ∃ A : X → Y, ContinuousOn A Σ₁ ∧
        (∀ x ∈ Σ₁, (F ((1/2:ℝ) • dlsPowerPoint P x)).val =
          ∑ i : Fin P, Multiset.replicate K (A (dlsOrbitPoint i x))) ∧
        ∀ x ∈ Σ₁, Function.Injective (fun i : Fin P => A (dlsOrbitPoint i x)) := by
  have hg : g ∈ ({g} : Finset _) := Finset.mem_singleton.mpr rfl
  have hp := h.denominator
  have heq := h.count
  rw [Finset.sum_singleton,zero_add,mul_comm] at heq
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (((1/2:ℝ):ℂ)) hp
  have hc' : c ≠ 0 := fun hz => by rw [hz,zero_pow hp.ne'] at hc; norm_num at hc
  obtain ⟨A,_,hg',hi⟩ := h.monomial g hg
  let Z (y : X) := A ((c * dlsPlane.symm y)^k)
  refine ⟨P,m g,hP,h.positive g hg,heq,Z,by unfold Z; fun_prop,?_,?_⟩
  · intro x hx
    have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hxb : (1/2:ℝ) • dlsPowerPoint P x ∈ 𝔹 := by
      rw [mem_ball_zero_iff,norm_smul,dlsPowerPoint_norm,hnx,one_pow]
      norm_num
    rw [h.expansion _ hxb,Multiset.replicate_zero,zero_add,Finset.sum_singleton]
    have he : (g ((1/2:ℝ) • dlsPowerPoint P x)).val =
        (List.ofFn (fun i : Fin P => Z (dlsOrbitPoint i x)) : Multiset Y) := by
      rw [hg',dlsMonomial,Function.comp_apply,map_smul,dlsPowerPoint,dlsPlane.symm_apply_apply,
        Complex.real_smul,← hc,← mul_pow,← rollDisk_labels]
      simp only [Z,dlsOrbitPoint,dlsPlane.symm_apply_apply,dlsRootRotation_apply,dlsRootOrbit,
        mul_assoc]
    rw [he,replicated_labels]
  intro x hx i j he
  have hnx : x ≠ 0 := by
    rw [← norm_ne_zero_iff,mem_sphere_zero_iff_norm.mp hx]
    exact one_ne_zero
  have hz := mul_ne_zero hc' ((map_ne_zero_iff _ dlsPlane.symm.injective).mpr hnx)
  have hpow := hi (.inl hP) he
  simp only [dlsOrbitPoint,dlsPlane.symm_apply_apply,dlsRootRotation_apply,dlsRootOrbit,
    ← mul_assoc,mul_pow] at hpow
  rw [← mul_pow c _ k] at hpow
  have hh := mul_left_cancel₀ (pow_ne_zero k hz) hpow
  have hw := (Complex.isPrimitiveRoot_exp P hp.ne').pow_of_coprime k h.coprime
  rw [← pow_mul,← pow_mul,mul_comm i.val,mul_comm j.val,pow_mul,pow_mul] at hh
  exact Fin.ext (hw.pow_inj i.isLt j.isLt hh)

/-- Boundary dichotomy in the proof of DLS Theorem 0.12. The group
alternative needs no conformality assertion for single-valued branches. -/
theorem dls_branch_split [NeZero n] [NeZero Q] (hα : 0 < α)
    (hc : ContinuousOn F 𝔹) (hh : IsDLSHomogeneous F 0 1 α) (hm : IsDirMinimizing 𝒟 F)
    (hz : ∀ x ∈ 𝔹, sheetBarycenter (F x) = 0) (hn : ∃ x ∈ 𝔹, F x ≠ Sym.replicate Q 0) :
    (∃ K L : ℕ, 0 < K ∧ 0 < L ∧ K+L=Q ∧
      ∃ (U : X → Sym Y K) (V : X → Sym Y L),
        ContinuousOn U Γ ∧ ContinuousOn V Γ ∧
        (∀ x ∈ Γ, (U x).val + (V x).val = (F x).val) ∧
        ∀ x ∈ Γ, ∀ a ∈ U x, a ∉ V x) ∨
    (∃ P K : ℕ, 1 < P ∧ 0 < K ∧ P*K=Q ∧
      ∃ A : X → Y, ContinuousOn A Σ₁ ∧
        (∀ x ∈ Σ₁, (F ((1/2:ℝ) • dlsPowerPoint P x)).val =
          ∑ i : Fin P, Multiset.replicate K (A (dlsOrbitPoint i x))) ∧
        ∀ x ∈ Σ₁, Function.Injective (fun i : Fin P => A (dlsOrbitPoint i x))) := by
  classical
  obtain ⟨k,P,s,S,m,h⟩ := dls_proposition_5_1_expansion hα hc hh hm hn
  by_cases h' : 2 ≤ S.card ∨ 0 < s
  · exact .inl (split_many h h')
  have hp := h.denominator
  have hP : 1 < P := lt_of_le_of_ne hp (fun e => h' (h.two_or_zero hz hn e.symm))
  have hS : 0 < S.card := Finset.card_pos.mpr h.nonempty
  obtain ⟨g,rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
  have hs : s = 0 := by omega
  subst s
  exact .inr (split_one h hP)

end LeanGeometry.QValued
