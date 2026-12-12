module

public import LeanGeometry.GMT.QValued.MatchingTopology
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! # Lipschitz decomposition of separated unordered maps

De Lellis–Spadaro, Proposition 1.6. An optimal matching to one reference value
transports a separated partition to every point. No optimal matching between
two other values can cross the transported partition.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Function
variable {Q : ℕ} {E X : Type*} [NormedAddCommGroup E]

private theorem separated_partition (a : Fin Q → E) {d : ℝ} (hd : 0 ≤ d)
    {u v : Fin Q} (hfar : ((Q : ℝ) - 1)*d < dist (a u) (a v)) :
    ∃ s : Finset (Fin Q), s.Nonempty ∧ sᶜ.Nonempty ∧
      ∀ i ∈ s, ∀ j ∉ s, d < dist (a i) (a j) := by
  classical
  let good (s : Finset (Fin Q)) := u ∈ s ∧ ∀ i ∈ s, ∀ j ∈ s,
    dist (a i) (a j) ≤ ((s.card : ℝ)-1)*d
  have hsing : good {u} := by simp [good]
  let all := Finset.univ.filter good
  have hne : all.Nonempty := ⟨{u}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsing⟩⟩
  obtain ⟨s, hs, hmax⟩ := all.exists_max_image Finset.card hne
  have hgood : good s := (Finset.mem_filter.mp hs).2
  have hv : v ∉ s := by
    intro h
    have hc : (s.card : ℝ) ≤ Q := by exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin Q))
    exact (not_lt_of_ge ((hgood.2 u hgood.1 v h).trans (mul_le_mul_of_nonneg_right (by linarith) hd))) hfar
  refine ⟨s, ⟨u,hgood.1⟩, ⟨v,Finset.mem_compl.mpr hv⟩, ?_⟩
  intro i hi j hj
  by_contra! hclose
  have hcard : ((insert j s).card : ℝ) = s.card + 1 := by simp [Finset.card_insert_of_notMem hj]
  have hpoint (k : Fin Q) (hk : k ∈ s) : dist (a k) (a j) ≤ (s.card : ℝ)*d := by
    calc
      _ ≤ dist (a k) (a i) + dist (a i) (a j) := dist_triangle _ _ _
      _ ≤ ((s.card : ℝ)-1)*d + d := add_le_add (hgood.2 _ hk _ hi) hclose
      _ = _ := by ring
  have hg' : good (insert j s) := by
    refine ⟨Finset.mem_insert_of_mem hgood.1, ?_⟩
    intro x hx y hy
    rw [hcard, add_sub_cancel_right]
    rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
    · simpa using mul_nonneg (Nat.cast_nonneg s.card) hd
    · rw [dist_comm]; exact hpoint y hy
    · exact hpoint x (by assumption)
    · exact (hgood.2 _ hx _ hy).trans (mul_le_mul_of_nonneg_right (by linarith) hd)
  have := hmax (insert j s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg'⟩)
  simp [Finset.card_insert_of_notMem hj] at this

private def part (s : Finset (Fin Q)) (a : Fin Q → E) : Sym E s.card :=
  ⟨s.val.map a, by simp⟩

omit [NormedAddCommGroup E] in
private theorem enumerate_part {s : Finset (Fin Q)} (e : Fin s.card ≃ s) (a : Fin Q → E) :
    (List.ofFn (fun i => a (e i)) : Multiset E) = (part s a).val := by
  classical
  rw [← Fin.univ_val_map]
  have hmap : Finset.univ.val.map e = Finset.univ.val := by
    exact (Finset.map_val e.toEmbedding Finset.univ).symm.trans (congrArg Finset.val (Finset.map_univ_equiv e))
  calc
    _ = (Finset.univ.val.map e).map (fun x : s => a x) := (Multiset.map_map ..).symm
    _ = _ := by
      rw [hmap]
      simpa [part, Subtype.restrict_def] using (Finset.univ_val_map_subtype_restrict a (· ∈ s))

attribute [local instance] matchingMetric

private theorem part_cost_sq_le {s : Finset (Fin Q)} (a b : Fin Q → E) (p : Equiv.Perm (Fin Q))
    (hp : ∀ i, p i ∈ s ↔ i ∈ s) :
    matchingDist (part s a) (part s b) ^ 2 ≤ ∑ i ∈ s, dist (a i) (b (p i)) ^ 2 := by
  classical
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let q := p.subtypePerm hp
  have h := matchingDist_le_pairingCost _ _ (enumerate_part e a) (enumerate_part (e.trans q) b)
  have hnn : 0 ≤ matchingDist (part s a) (part s b) := by
    exact (show 0 ≤ dist (part s a) (part s b) from dist_nonneg)
  apply (pow_le_pow_left₀ hnn h 2).trans
  rw [pairingCost_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  let c (i : Fin Q) := dist (a i) (b (p i)) ^ 2
  change (∑ i, c (e i)) ≤ ∑ i ∈ s, c i
  rw [Equiv.sum_comp e (fun i : s => c i), Finset.sum_coe_sort]

private theorem cost_coordinate_le (a b : Fin Q → E) (i : Fin Q) :
    dist (a i) (b i) ≤ pairingCost a b :=
  PiLp.dist_apply_le (WithLp.toLp 2 a) (WithLp.toLp 2 b) i

private theorem optimal_cost (s t : Sym E Q) :
    ∃ p : Equiv.Perm (Fin Q), pairingCost (sheets s) (sheets t ∘ p) = matchingDist s t := by
  obtain ⟨p,h⟩ := matchingDist_attained s t
  exact ⟨p,(pairingCost_eq _ _).trans h.symm⟩

private theorem pairingCost_sq (a b : Fin Q → E) :
    pairingCost a b ^ 2 = ∑ i, dist (a i) (b i) ^ 2 := by
  rw [pairingCost_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- Concatenating optimal matchings gives an upper bound for the cost of a union.
The two summands may have common support, and multiplicities are retained. -/
theorem matchingDist_sq_le_add {K L : ℕ} {A B : Sym E Q} {g g' : Sym E K} {h h' : Sym E L}
    (ha : g.val + h.val = A.val) (hb : g'.val + h'.val = B.val) :
    matchingDist A B ^ 2 ≤ matchingDist g g' ^ 2 + matchingDist h h' ^ 2 := by
  have hc : K + L = Q := by
    simpa only [Multiset.card_add, g.property, h.property, A.property]
      using congrArg Multiset.card ha
  subst Q
  obtain ⟨p,hp⟩ := optimal_cost g g'
  obtain ⟨q,hq⟩ := optimal_cost h h'
  have he (u : Sym E K) (v : Sym E L) (σ : Equiv.Perm (Fin K)) (τ : Equiv.Perm (Fin L)) :
      (List.ofFn (Fin.append (sheets u ∘ σ) (sheets v ∘ τ)) : Multiset E) = u.val + v.val := by
    rw [List.ofFn_fin_append, ← Multiset.coe_add]
    exact congrArg₂ (· + ·)
      ((Multiset.coe_eq_coe.mpr (σ.ofFn_comp_perm _)).trans (ofFn_sheets u))
      ((Multiset.coe_eq_coe.mpr (τ.ofFn_comp_perm _)).trans (ofFn_sheets v))
  have hle := matchingDist_le_pairingCost A B
    ((he g h (Equiv.refl _) (Equiv.refl _)).trans ha) ((he g' h' p q).trans hb)
  refine (pow_le_pow_left₀ (show 0 ≤ dist A B from dist_nonneg) hle 2).trans ?_
  rw [← hp, ← hq, pairingCost_sq, pairingCost_sq, pairingCost_sq, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Function.comp_apply, Equiv.refl_apply, le_refl]

/-- Split along a partition of a reference tuple. The cost of crossing the partition
exceeds the diameter bound, so the two projected costs add in squares. -/
theorem matching_split_of_partition (f : X → Sym E Q) (T : Sym E Q) {R D : ℝ}
    (hf : ∀ x, matchingDist T (f x) ≤ R) (hdiam : ∀ x y, matchingDist (f x) (f y) ≤ D)
    (s : Finset (Fin Q)) (hs : s.Nonempty) (hcs : sᶜ.Nonempty)
    (hsep : ∀ i ∈ s, ∀ j ∉ s, 2*R + D < dist (sheets T i) (sheets T j)) :
    ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ K + L = Q ∧
      ∃ g : X → Sym E K, ∃ h : X → Sym E L,
        (∀ x, (g x).val + (h x).val = (f x).val) ∧
        (∀ x y, ∀ v ∈ g x, ∀ w ∈ h y, D < dist v w) ∧
        ∀ x y, matchingDist (f x) (f y) ^ 2 =
          matchingDist (g x) (g y) ^ 2 + matchingDist (h x) (h y) ^ 2 := by
  classical
  let a := sheets T
  choose p hp using fun x => optimal_cost T (f x)
  let b (x : X) := sheets (f x) ∘ p x
  have href (x : X) (k : Fin Q) : dist (a k) (b x k) ≤ R :=
    (cost_coordinate_le a (b x) k).trans ((hp x).le.trans (hf _))
  have hval (x : X) : (part s (b x)).val + (part sᶜ (b x)).val = (f x).val := by
    change s.val.map (b x) + sᶜ.val.map (b x) = _
    rw [← Multiset.map_add]
    have huniv : s.val + sᶜ.val = Finset.univ.val := by
      change (s.disjUnion sᶜ (Finset.disjoint_left.mpr (fun _ hi hc => (Finset.mem_compl.mp hc) hi))).val = _
      rw [Finset.disjUnion_eq_union, Finset.union_compl]
    rw [huniv, Fin.univ_val_map]
    exact (Multiset.coe_eq_coe.mpr ((p x).ofFn_comp_perm _)).trans (ofFn_sheets _)
  refine ⟨s.card, sᶜ.card, Finset.card_pos.mpr hs, Finset.card_pos.mpr hcs, by simp,
    fun x => part s (b x), fun x => part sᶜ (b x), hval, ?_, ?_⟩
  · intro x y v hv w hw
    obtain ⟨k,hk,rfl⟩ := Multiset.mem_map.mp (show v ∈ s.val.map (b x) from hv)
    obtain ⟨l,hl,rfl⟩ := Multiset.mem_map.mp (show w ∈ sᶜ.val.map (b y) from hw)
    have hfar : 2*R + D < dist (a k) (a l) := hsep k hk l (Finset.mem_compl.mp hl)
    have ht := dist_triangle4 (a k) (b x k) (b y l) (a l)
    have h₁ := href x k
    have h₂ := href y l
    rw [dist_comm] at h₂
    linarith
  intro x y
  apply le_antisymm (matchingDist_sq_le_add (hval x) (hval y))
  obtain ⟨π, hπ⟩ := optimal_cost (f x) (f y)
  let q := (p x).trans (π.trans (p y).symm)
  have hq : pairingCost (b x) (b y ∘ q) = matchingDist (f x) (f y) := by
    rw [← hπ, ← pairingCost_relabel (sheets (f x)) (sheets (f y) ∘ π) (p x)]
    congr 1
    funext k
    simp [b, q]
  have hmem (k : Fin Q) : q k ∈ s ↔ k ∈ s := by
    have h1 : dist (b x k) (b y (q k)) ≤ D :=
      (cost_coordinate_le (b x) (b y ∘ q) k).trans (hq.le.trans (hdiam x y))
    have h2 : dist (a k) (a (q k)) ≤ 2*R + D := by
      have ht := dist_triangle4 (a k) (b x k) (b y (q k)) (a (q k))
      have h₁ := href x k
      have h₂ := href y (q k)
      rw [dist_comm] at h₂
      linarith
    constructor
    · intro hk
      by_contra hn
      exact (hsep _ hk _ hn).not_ge ((dist_comm _ _).trans_le h2)
    · intro hk
      by_contra hn
      exact (hsep _ hk _ hn).not_ge h2
  apply (add_le_add (part_cost_sq_le _ _ q hmem)
    (part_cost_sq_le _ _ q (s := sᶜ) (fun k => by simpa using not_congr (hmem k)))).trans
  rw [Finset.sum_add_sum_compl, ← hq, pairingCost_sq]
  exact le_rfl

/-- DLS Proposition 1.6 in terms of an upper bound R on the oscillation in the
matching metric. The two output maps have no common sheet at any point and
each pairwise distance is bounded by the corresponding input distance. -/
theorem lipschitz_decomposition_of_oscillation (f : X → Sym E Q) (x₀ : X) {R : ℝ}
    (hR : 0 ≤ R) (hf : ∀ x y, matchingDist (f x) (f y) ≤ R)
    {i j : Fin Q} (hfar : 3 * ((Q : ℝ)-1) * R < dist (sheets (f x₀) i) (sheets (f x₀) j)) :
    ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ K + L = Q ∧
      ∃ g : X → Sym E K, ∃ h : X → Sym E L,
      (∀ x, (g x).val + (h x).val = (f x).val) ∧
      (∀ x v, v ∈ (g x).val → v ∉ (h x).val) ∧
      ∀ x y, matchingDist (g x) (g y) ≤ matchingDist (f x) (f y) ∧
        matchingDist (h x) (h y) ≤ matchingDist (f x) (f y) := by
  obtain ⟨s, hs, hcs, hsep⟩ := separated_partition (sheets (f x₀)) (d := 3*R)
    (by positivity) (u := i) (v := j) (by linarith)
  obtain ⟨K,L,hK,hL,hcard,g,h,hval,hdis,hsq⟩ :=
    matching_split_of_partition f (f x₀) (hf x₀) hf s hs hcs
      (fun k hk l hl => by linarith [hsep k hk l hl])
  refine ⟨K,L,hK,hL,hcard,g,h,hval,?_,?_⟩
  · intro x v hv hw
    have := hdis x x v hv v hw
    rw [dist_self] at this
    exact this.not_ge hR
  intro x y
  have hn : 0 ≤ matchingDist (f x) (f y) := (show 0 ≤ dist (f x) (f y) from dist_nonneg)
  constructor <;> nlinarith [hsq x y, sq_nonneg (matchingDist (g x) (g y)),
    sq_nonneg (matchingDist (h x) (h y))]

/-- DLS Proposition 1.6. The domain X may be any metric subspace. Using the extended
diameter also covers a constant map on an unbounded domain. -/
theorem lipschitz_decomposition [PseudoMetricSpace X] {κ : NNReal}
    {f : X → Sym E Q} (hf : LipschitzWith κ f) (x₀ : X) {i j : Fin Q}
    (hfar : ENNReal.ofReal (3 * ((Q : ℝ)-1)) * ((κ : ENNReal) * Metric.ediam (univ : Set X)) <
      edist (sheets (f x₀) i) (sheets (f x₀) j)) :
    ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ K + L = Q ∧
      ∃ g : X → Sym E K, ∃ h : X → Sym E L,
      LipschitzWith κ g ∧ LipschitzWith κ h ∧
      (∀ x, (g x).val + (h x).val = (f x).val) ∧
      (∀ x v, v ∈ (g x).val → v ∉ (h x).val) := by
  let D := (κ : ENNReal) * Metric.ediam (univ : Set X)
  have hij : i ≠ j := by
    rintro rfl
    simp at hfar
  have hQ : 1 < Q := by
    by_contra! hn
    exact hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))
  have hc : 0 < 3 * ((Q : ℝ)-1) := by
    have hh : (1 : ℝ) < Q := by exact_mod_cast hQ
    linarith
  have hD : D ≠ ⊤ := by
    change ENNReal.ofReal _ * D < _ at hfar
    intro hd
    rw [hd, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hfar
    exact (not_lt_of_ge le_top) hfar
  have hbound (x y : X) : matchingDist (f x) (f y) ≤ D.toReal := by
    change dist (f x) (f y) ≤ _
    rw [dist_edist]
    apply ENNReal.toReal_mono hD
    apply (hf x y).trans
    change _ ≤ (κ : ENNReal) * Metric.ediam (univ : Set X)
    gcongr
    exact Metric.edist_le_ediam_of_mem (Set.mem_univ x) (Set.mem_univ y)
  have hfar' := (ENNReal.toReal_lt_toReal (ne_top_of_lt (hfar.trans_le le_top)) (edist_ne_top _ _)).mpr hfar
  change (ENNReal.ofReal _ * D).toReal < _ at hfar'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ← dist_edist] at hfar'
  obtain ⟨K,L,hK,hL,hcard,g,h,hval,hdis,hcost⟩ :=
    lipschitz_decomposition_of_oscillation f x₀ ENNReal.toReal_nonneg hbound hfar'
  exact ⟨K, L, hK, hL, hcard, g, h,
    LipschitzWith.of_dist_le_mul (fun x y => (hcost x y).1.trans (hf.dist_le_mul x y)),
    LipschitzWith.of_dist_le_mul (fun x y => (hcost x y).2.trans (hf.dist_le_mul x y)), hval, hdis⟩

end LeanGeometry.QValued
