module

public import LeanGeometry.GMT.QValued.DLSRoll
import LeanGeometry.GMT.QValued.DLSLipschitz
import LeanGeometry.GMT.QValued.DLSWhiteEnergy
import LeanGeometry.GMT.QValued.DLSComplexInterior

/-! # Matching estimates for the union of multivalued branches -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {m n P K Q N : ℕ}
local notation "X" => Source 2
local notation "Y" => Source n
local notation "Z" => Sym Y K
local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
variable {ξ : Sym (Source n) K → Source N} {C : ℝ≥0}

private theorem blockCard (a : Fin P → Z) :
    Multiset.card (∑ i, (a i).val) = P * K := by
  let φ : Multiset Y →+ ℕ :=
    ⟨⟨Multiset.card,Multiset.card_zero⟩,Multiset.card_add⟩
  change φ _ = _
  rw [map_sum]
  exact (Finset.sum_congr rfl (fun i _ => (a i).property)).trans (by simp)

theorem dls_match_blocks (A B : Sym Y Q) (a b : Fin P → Z)
    (ha : A.val = ∑ i, (a i).val) (hb : B.val = ∑ i, (b i).val) :
    dist A B ^ 2 ≤ ∑ i, dist (a i) (b i) ^ 2 := by
  induction P generalizing Q with
  | zero =>
    have he : A = B := Subtype.ext (by rw [ha,hb]; simp)
    simp [he]
  | succ P ih =>
    let U : Sym Y (P*K) := ⟨_,blockCard (a ∘ Fin.succ)⟩
    let V : Sym Y (P*K) := ⟨_,blockCard (b ∘ Fin.succ)⟩
    rw [Fin.sum_univ_succ] at ha hb ⊢
    have hh := matchingDist_sq_le_add (A:=A) (B:=B) (g:=a 0) (g':=b 0) (h:=U) (h':=V)
      ha.symm hb.symm
    exact hh.trans (add_le_add le_rfl (ih U V (a ∘ Fin.succ) (b ∘ Fin.succ) rfl rfl))

@[expose] def dlsBlockVector (ξ : Z → Source N) (a : Fin P → Z) :
    PiLp 2 (fun _ : Fin P => Source N) := WithLp.toLp 2 (ξ ∘ a)

private theorem block_le {A B : Sym Y Q} {a b : Fin P → Z}
    (ha : A.val = ∑ i, (a i).val) (hb : B.val = ∑ i, (b i).val)
    (hc : ∀ i, dist (a i) (b i) ≤ C * dist (ξ (a i)) (ξ (b i))) :
    dist A B ≤ C * dist (dlsBlockVector ξ a) (dlsBlockVector ξ b) := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (dls_match_blocks _ _ a b ha hb).trans ?_
  rw [mul_pow,PiLp.dist_eq_of_L2,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (pow_le_pow_left₀ dist_nonneg (hc i) 2).trans_eq (mul_pow ..)

theorem dls_match_encoded_blocks {A B : Sym Y Q} {a b : Fin P → Z}
    (ha : A.val = ∑ i, (a i).val) (hb : B.val = ∑ i, (b i).val)
    (hc : ∀ u v, dist u v ≤ C * dist (ξ u) (ξ v)) :
    dist A B ≤ C * dist (forgetLabels (dlsBlockVector ξ a)) (forgetLabels (dlsBlockVector ξ b)) := by
  let U := forgetLabels (dlsBlockVector ξ a)
  let V := forgetLabels (dlsBlockVector ξ b)
  obtain ⟨p,hp⟩ := matchingDist_attained U V
  obtain ⟨q,hq⟩ := enumeration_perm (a:=sheets U) (b:=ξ ∘ a) (ofFn_sheets U)
  obtain ⟨l,hl⟩ := enumeration_perm (a:=sheets V) (b:=ξ ∘ b) (ofFn_sheets V)
  have ha' : A.val = ∑ i, ((a ∘ q) i).val := ha.trans (Equiv.sum_comp q (fun i => (a i).val)).symm
  have hb' : B.val = ∑ i, ((b ∘ (p.trans l)) i).val :=
    hb.trans (Equiv.sum_comp (p.trans l) (fun i => (b i).val)).symm
  refine (block_le (a:=a ∘ q) (b:=b ∘ (p.trans l)) (ξ:=ξ) (C:=C) ha' hb'
    (fun _ => hc ..)).trans_eq ?_
  congr 1
  change _ = matchingDist U V
  rw [hp,PiLp.dist_eq_of_L2,← hq,← hl]
  rfl

theorem dls_block_cover (P : ℕ)
    (hloc : ∀ a, ∃ δ > (0:ℝ), ∀ t, dist a t < δ → dist (ξ a) (ξ t) = dist a t) :
    ∃ U : ((Fin P → ℕ × ℕ) × ℕ × ℕ) → Set (Fin P → Z), (∀ a, ∃ k, a ∈ U k) ∧
      ∀ k, ∀ a ∈ U k, ∀ b ∈ U k, ∀ (Q : ℕ) (A B : Sym Y Q),
        A.val = (∑ i, (a i).val) → B.val = (∑ i, (b i).val) →
          dist A B ≤ dist (forgetLabels (dlsBlockVector ξ a)) (forgetLabels (dlsBlockVector ξ b)) := by
  let : Nonempty Z := ⟨Sym.replicate K 0⟩
  let : ProperSpace Z := matching_properSpace
  obtain ⟨S,hS,he⟩ := dls_countable_isometry_cover hloc
  obtain ⟨T,hT,hf⟩ := dls_countable_isometry_cover
    (forgetLabels_pointed_isometry (Q:=P) (E:=Source N))
  refine ⟨fun k => {a | (∀ i, a i ∈ S (k.1 i)) ∧ dlsBlockVector ξ a ∈ T k.2},
    fun a => ?_,fun k a ha b hb _ A B hA hB => ?_⟩
  · choose l hl using fun i => hS (a i)
    obtain ⟨j,hj⟩ := hT (dlsBlockVector ξ a)
    exact ⟨(l,j),hl,hj⟩
  rw [hf k.2 _ ha.2 _ hb.2]
  simpa only [NNReal.coe_one,one_mul] using
    (block_le (ξ:=ξ) (C:=1) (a:=a) (b:=b) hA hB (fun i => by
      rw [he _ _ (ha.1 i) _ (hb.1 i),NNReal.coe_one,one_mul]))

end LeanGeometry.QValued
