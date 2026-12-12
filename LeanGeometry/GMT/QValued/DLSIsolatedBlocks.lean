module

public import LeanGeometry.GMT.QValued.DLSRollReverse
public import LeanGeometry.GMT.QValued.DLSSupport
public import LeanGeometry.GMT.QValued.HirschClustering

/-! # Transport of separated finite clusters by optimal matchings -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {n P Q : ℕ} {Ω : Opens (Source 2)} {f g : Source 2 → Sym (Source n) Q}
local notation "μΩ" => volume.restrict (Ω : Set (Source 2))

variable {x y : Source 2} {r R α : ℝ}
local notation "X" => Source 2
variable {K L : ℕ} {A B' : Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym Y Q
local notation "o" => Sym.replicate Q (0:Y)

local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
local notation "𝔻" => ball (0:ℂ) 1
local notation "𝒰" => dlsUnitBall ℂ
local notation "μ" => volume.restrict 𝔻

local notation "𝔹c" => closedBall (0:X) 1
local notation "ν" => volume.restrict 𝔹
variable {ι : Type} [Fintype ι] {k : ι → ℕ}

theorem dlsSupportCard_add {T : Type*} {f : Sym T Q} {u : Sym T K} {v : Sym T L}
    (he : u.val + v.val = f.val) (hd : ∀ a ∈ u, ∀ b ∈ v, a ≠ b) :
    dlsSupportCard f = dlsSupportCard u + dlsSupportCard v := by
  classical
  unfold dlsSupportCard
  rw [← he,Multiset.toFinset_add]
  apply Finset.card_union_of_disjoint
  exact Finset.disjoint_left.mpr fun a ha ha' =>
    hd a (Multiset.mem_toFinset.mp ha) a (Multiset.mem_toFinset.mp ha') rfl

theorem dlsSupportCard_sum {T : Type*} {f : Sym T Q} {a : ∀ i, Sym T (k i)}
    (he : f.val = ∑ i, (a i).val)
    (hd : ∀ i j, i ≠ j → ∀ v ∈ a i, ∀ w ∈ a j, v ≠ w) :
    dlsSupportCard f = ∑ i, dlsSupportCard (a i) := by
  classical
  unfold dlsSupportCard
  rw [he]
  suffices ∀ s : Finset ι, (∑ i ∈ s, (a i).val).toFinset.card =
      ∑ i ∈ s, (a i).val.toFinset.card from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Multiset.toFinset_add,← ih]
    apply Finset.card_union_of_disjoint
    refine Finset.disjoint_left.mpr fun v hv hw => ?_
    obtain ⟨j,hj,hj'⟩ := Multiset.mem_sum.mp (Multiset.mem_toFinset.mp hw)
    exact hd i j (by rintro rfl;contradiction) v (Multiset.mem_toFinset.mp hv) v hj' rfl

theorem dls_block_filter {T : Type*} {A : Multiset T} {a : ι → Multiset T}
    (he : A = ∑ i, a i) (i : ι) (p : T → Prop) [DecidablePred p]
    (hp : ∀ v ∈ a i, p v) (hq : ∀ j, j ≠ i → ∀ v ∈ a j, ¬ p v) :
    A.filter p = a i := by
  let F : Multiset T →+ Multiset T :=
    ⟨⟨Multiset.filter p,Multiset.filter_zero p⟩,Multiset.filter_add p⟩
  change F A = a i
  rw [he,map_sum,Finset.sum_eq_single i]
  · exact Multiset.filter_eq_self.mpr hp
  · exact fun j _ hj => Multiset.filter_eq_nil.mpr (hq j hj)
  · simp

variable {U V : Sym (Source n) Q} {a b : ∀ i, Sym (Source n) (k i)}

private theorem cluster_labels (s : Finset (Fin Q)) (h : s.card = K) :
    ∃ e : Fin K ≃ s, ∀ c : Fin Q → Y, (List.ofFn (fun i => c (e i)) : Multiset Y) = s.val.map c := by
  classical
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans h)).symm
  refine ⟨e,fun c => ?_⟩
  rw [← Fin.univ_val_map]
  have hm : Finset.univ.val.map e = Finset.univ.val := by
    exact (Finset.map_val e.toEmbedding Finset.univ).symm.trans
      (congrArg Finset.val (Finset.map_univ_equiv e))
  calc
    _ = (Finset.univ.val.map e).map (fun x : s => c x) := (Multiset.map_map ..).symm
    _ = _ := by
      rw [hm]
      simpa [Subtype.restrict_def] using (Finset.univ_val_map_subtype_restrict c (· ∈ s))


private theorem cluster_dist {s : Finset (Fin Q)} {A B : Sym Y K} (u v : Fin Q → Y)
    (hu : s.val.map u = A.val) (hv : s.val.map v = B.val) :
    dist A B ^ 2 ≤ ∑ j ∈ s, dist (u j) (v j) ^ 2 := by
  have h : s.card = K := by simpa using (congrArg Multiset.card hu).trans A.property
  obtain ⟨e,he⟩ := cluster_labels (n:=n) s h
  apply (pow_le_pow_left₀ dist_nonneg
    (matchingDist_le_pairingCost A B ((he u).trans hu) ((he v).trans hv)) 2).trans
  rw [pairingCost_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  let c (j : Fin Q) := dist (u j) (v j) ^ 2
  change (∑ j, c (e j)) ≤ ∑ j ∈ s, c j
  rw [Equiv.sum_comp e (fun j : s => c j),Finset.sum_coe_sort]

theorem dls_match_from_separated (V : Z)
    (he : U.val = ∑ i, (a i).val)
    (hd : ∀ i j, i ≠ j → ∀ v ∈ a i, ∀ w ∈ a j, v ≠ w) :
    ∃ b : ∀ i, Sym Y (k i), V.val = ∑ i, (b i).val ∧
      (∑ i, dist (a i) (b i) ^ 2) ≤ dist U V ^ 2 := by
  classical
  obtain ⟨p,hp⟩ := matchingDist_attained U V
  let u := sheets U
  let v := sheets V ∘ p
  have hu : Finset.univ.val.map u = U.val := (Fin.univ_val_map _).trans (ofFn_sheets _)
  have hv : Finset.univ.val.map v = V.val := (Fin.univ_val_map _).trans
    ((Multiset.coe_eq_coe.mpr (p.ofFn_comp_perm _)).trans (ofFn_sheets _))
  have he' (j : Fin Q) : ∃ i, u j ∈ a i := by
    have hm : u j ∈ ∑ i, (a i).val := by
      rw [← he,← hu]
      exact Multiset.mem_map.mpr ⟨j,Finset.mem_val.mpr (Finset.mem_univ _),rfl⟩
    obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hm
    exact ⟨i,hi⟩
  choose I hI using he'
  let s (i : ι) := Finset.univ.filter fun j => I j = i
  have hs (i : ι) : (s i).val.map u = (a i).val := by
    have h : s i = Finset.univ.filter (fun j => u j ∈ a i) := by
      ext j
      simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun hi => hi ▸ hI j,fun hj => by
        by_contra hn
        exact hd _ _ hn _ (hI j) _ hj rfl⟩
    have ht := dls_block_filter he i (· ∈ a i) (fun _ h => h)
      (fun j hj w hw ha => hd _ _ hj _ hw _ ha rfl)
    rw [← hu,Multiset.filter_map] at ht
    rw [h]
    exact ht
  let b (i : ι) : Sym Y (k i) := ⟨(s i).val.map v,by
    rw [Multiset.card_map,← Multiset.card_map u,hs]
    exact (a i).property⟩
  refine ⟨b,?_,?_⟩
  · let M : Multiset (Fin Q) →+ Multiset Y :=
      ⟨⟨Multiset.map v,Multiset.map_zero _⟩,Multiset.map_add _⟩
    have hpart : (∑ i, (s i).val) = Finset.univ.val := by
      simpa only [Finset.sum_multiset_singleton,s] using
        Finset.sum_fiberwise Finset.univ I (fun j => ({j} : Multiset (Fin Q)))
    change V.val = ∑ i, M (s i).val
    rw [← map_sum,hpart]
    exact hv.symm
  · refine (Finset.sum_le_sum (fun i _ => cluster_dist (B:=b i) u v (hs i) rfl)).trans ?_
    unfold s
    rw [Finset.sum_fiberwise Finset.univ I (fun j => dist (u j) (v j) ^ 2)]
    change _ ≤ matchingDist U V ^ 2
    rw [hp,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact le_rfl


theorem dls_cluster_close {v : Y} (hv : v ∈ U) (V : Z) :
    ∃ w ∈ V, dist v w ≤ dist U V := by
  obtain ⟨i,rfl⟩ := (sheets_range U _).mp hv
  obtain ⟨p,hp⟩ := matchingDist_attained U V
  refine ⟨_,(sheets_range V _).mpr ⟨p i,rfl⟩,?_⟩
  have h : dist (sheets U i) (sheets V (p i)) ≤ pairingCost (sheets U) (sheets V ∘ p) :=
    PiLp.dist_apply_le (WithLp.toLp 2 (sheets U)) (WithLp.toLp 2 (sheets V ∘ p)) i
  exact h.trans_eq ((pairingCost_eq _ _).trans hp.symm)

theorem dls_cluster_cost_of_separation (hu : U.val = ∑ i, (a i).val)
    (hv : V.val = ∑ i, (b i).val)
    (ha : ∀ i j, i ≠ j → ∀ v ∈ a i, ∀ w ∈ a j, v ≠ w)
    (hb : ∀ i j, i ≠ j → ∀ v ∈ b i, ∀ w ∈ b j, v ≠ w)
    (hd : ∀ i j, i ≠ j → ∀ v ∈ a i, ∀ w ∈ b j, dist U V < dist v w) :
    (∑ i, dist (a i) (b i) ^ 2) ≤ dist U V ^ 2 := by
  classical
  obtain ⟨c,hc,hcost⟩ := dls_match_from_separated V hu ha
  have hm (i : ι) (v : Y) (h : v ∈ c i) : v ∈ b i := by
    have he : v ∈ ∑ j, (b j).val := by
      rw [← hv,hc]
      exact Multiset.mem_sum.mpr ⟨i,Finset.mem_univ _,h⟩
    obtain ⟨j,_,hj⟩ := Multiset.mem_sum.mp he
    by_cases hi : i = j
    · subst j;exact hj
    obtain ⟨w,hw,hvw⟩ := dls_cluster_close h (a i)
    have hle := (Finset.single_le_sum (s:=Finset.univ) (f:=fun j => dist (a j) (c j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hcost
    rw [dist_comm v w,dist_comm (c i)] at hvw
    exact ((hd _ _ hi _ hw _ hj).not_ge
      (hvw.trans (le_of_sq_le_sq hle dist_nonneg))).elim
  have he : c = b := by
    funext i
    apply Subtype.ext
    have h1 := dls_block_filter hc i (· ∈ b i) (hm i)
      (fun j hj v hv' hvi => hb _ _ hj _ (hm j v hv') _ hvi rfl)
    have h2 := dls_block_filter hv i (· ∈ b i) (fun _ h => h)
      (fun j hj _ h h' => hb _ _ hj _ h _ h' rfl)
    exact h1.symm.trans h2
  rwa [← he]

end LeanGeometry.QValued
