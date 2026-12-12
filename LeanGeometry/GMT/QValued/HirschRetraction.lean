module

public import LeanGeometry.GMT.QValued.HirschRadial
public import LeanGeometry.GMT.QValued.HirschDLSSeparation
public import LeanGeometry.GMT.QValued.MatchingTopology
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The small-ball retraction of De Lellis–Spadaro and Hirsch

De Lellis–Spadaro, arXiv:0803.0060v4, Lemma 3.7 (pp. 36–37),
and the authors’ erratum §2.1 (pp. 1–2), formulas (2) and (3).
For a closed ball of radius r with 4r strictly less than the distance between
distinct support points of T, a wider annulus gives a retraction strictly
shortening all distinct pairs with at least one point outside the ball.
-/

public section
noncomputable section
namespace LeanGeometry.QValued

variable {E : Type*} {Q : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private abbrev Ordered (Q : ℕ) (E : Type*) := PiLp 2 (fun _ : Fin Q => E)

private def labels (S : Sym E Q) : Ordered Q E := WithLp.toLp 2 (sheets S)
private def relabel (p : Equiv.Perm (Fin Q)) : Ordered Q E ≃ₗᵢ[ℝ] Ordered Q E :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ E p.symm

private theorem relabel_apply (p : Equiv.Perm (Fin Q)) (x : Ordered Q E) (i : Fin Q) :
    relabel p x i = x (p i) := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem forget_labels (S : Sym E Q) : forgetLabels (labels S) = S :=
  Subtype.ext (ofFn_sheets _)

private theorem forget_relabel (p : Equiv.Perm (Fin Q)) (x : Ordered Q E) :
    forgetLabels (relabel p x) = forgetLabels x :=
  Subtype.ext (Multiset.coe_eq_coe.mpr (p.ofFn_comp_perm x.ofLp))

private theorem best_labeling (S T : Sym E Q) :
    ∃ p : Equiv.Perm (Fin Q), matchingDist S T = dist (labels S) (relabel p (labels T)) := by
  obtain ⟨p,hp⟩ := matchingDist_attained S T
  exact ⟨p, hp.trans (pairingCost_eq (sheets S) (sheets T ∘ p)).symm⟩

private def center (T S : Sym E Q) : Ordered Q E :=
  relabel (best_labeling S T).choose (labels T)

private theorem center_dist (T S : Sym E Q) :
    dist (labels S) (center T S) = matchingDist S T := (best_labeling S T).choose_spec.symm

private theorem forget_center (T S : Sym E Q) : forgetLabels (center T S) = T :=
  (forget_relabel _ _).trans (forget_labels T)

omit [InnerProductSpace ℝ E] in
private theorem center_gap {T : Sym E Q} {D : ℝ}
    (hgap : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → D ≤ dist a b)
    {c d : Ordered Q E} (hc : forgetLabels c = T) (hd : forgetLabels d = T)
    (hne : c ≠ d) : D ≤ dist c d := by
  have hcoord : ∃ i, c i ≠ d i := by
    by_contra! h
    exact hne (WithLp.ofLp_injective 2 (funext h))
  obtain ⟨i,hi⟩ := hcoord
  have hmem (x : Ordered Q E) (hx : forgetLabels x = T) : x i ∈ T := by
    rw [← hx]
    change x i ∈ (List.ofFn x.ofLp : List E)
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  exact (hgap _ (hmem c hc) _ (hmem d hd) hi).trans (PiLp.dist_apply_le c d i)

private def tapered (r k : ℝ) (c x : Ordered Q E) : Ordered Q E :=
  c + hirschRadial r k (x-c)

private theorem tapered_relabel (r k : ℝ) (p : Equiv.Perm (Fin Q)) (c x : Ordered Q E) :
    relabel p (tapered r k c x) = tapered r k (relabel p c) (relabel p x) := by
  simp only [tapered,map_add,hirschRadial_map,map_sub]

private def retract (r k : ℝ) (T S : Sym E Q) : Sym E Q :=
  forgetLabels (tapered r k (center T S) (labels S))

omit [InnerProductSpace ℝ E] in
private theorem forget_dist (x y : Ordered Q E) :
    matchingDist (forgetLabels x) (forgetLabels y) ≤ dist x y := by
  exact matchingDist_le_pairingCost _ _ (a := x.ofLp) (b := y.ofLp) rfl rfl

private theorem retract_bound {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (T S : Sym E Q) :
    matchingDist (retract r k T S) T ≤ hirschTaper r k (matchingDist S T) := by
  have hh := forget_dist (tapered r k (center T S) (labels S)) (center T S)
  rw [forget_center] at hh
  change matchingDist (retract r k T S) T ≤ _ at hh
  rw [tapered,dist_eq_norm,add_sub_cancel_left,hirschRadial_norm hr hk,
    ← dist_eq_norm,center_dist] at hh
  exact hh

private theorem retract_fixed {r k : ℝ} (T S : Sym E Q) (h : matchingDist S T ≤ r) :
    retract r k T S = S := by
  rw [retract,tapered,hirschRadial_fixed,add_sub_cancel,forget_labels]
  simpa only [← dist_eq_norm,center_dist] using h

omit [InnerProductSpace ℝ E] in
private theorem matching_nonneg (S T : Sym E Q) : 0 ≤ matchingDist S T := by
  let _ := matchingMetric Q E
  exact show 0 ≤ dist S T from dist_nonneg

/-- After aligning A and B optimally, their two optimal copies of T coincide
or are separated by at least D. In the second case the tail estimate for the
two radii controls the distance via T. This only needs 2L < D. -/
private theorem retract_uniform {r k L D ε : ℝ} (he : 0 < ε) (hr : 0 < r) (hk : 0 < k) (hk' : k < 1)
    (hL : r = k*(L-r)) (hrL : r < L) (hLD : 2*L < D)
    (T : Sym E Q) (hg : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → D ≤ dist a b)
    (A B : Sym E Q) (hout : r+ε ≤ matchingDist A T ∨ r+ε ≤ matchingDist B T) :
    matchingDist (retract r k T A) (retract r k T B) ≤ Real.sqrt (max k (r/(r+ε)))*matchingDist A B := by
  wlog hst : matchingDist A T ≤ matchingDist B T generalizing A B
  · rw [matchingDist_comm, matchingDist_comm A]
    exact this B A hout.symm (le_of_not_ge hst)
  let s := matchingDist A T
  let t := matchingDist B T
  let δ := matchingDist A B
  let C := Real.sqrt (max k (r/(r+ε)))
  have hM0 : 0 ≤ max k (r/(r+ε)) := hk.le.trans (le_max_left _ _)
  have hkC : k ≤ C := by
    have hC := Real.sq_sqrt hM0
    have hkk : k^2 ≤ k := by nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hk'.le)]
    dsimp only [C]
    nlinarith [le_max_left k (r/(r+ε)), Real.sqrt_nonneg (max k (r/(r+ε)))]
  have hcoef : k*δ ≤ C*δ := mul_le_mul_of_nonneg_right hkC (matching_nonneg A B)
  have htr : r+ε ≤ t := hout.elim (fun h => h.trans hst) id
  have htri : matchingDist (retract r k T A) (retract r k T B) ≤
      hirschTaper r k s + hirschTaper r k t := by
    calc _ ≤ _ := matchingDist_triangle _ T _
         _ ≤ _ := add_le_add (retract_bound hr hk T A)
           ((matchingDist_comm T _).le.trans (retract_bound hr hk T B))
  by_cases ht : L ≤ t
  · rw [hirschTaper_zero hk hL hrL ht,add_zero] at htri
    by_cases hs : L ≤ s
    · rw [hirschTaper_zero hk hL hrL hs] at htri
      exact htri.trans (mul_nonneg (Real.sqrt_nonneg _) (matching_nonneg A B))
    · have hgap : L-s ≤ δ := by
        have hh := matchingDist_triangle B A T
        rw [matchingDist_comm B A] at hh
        change t ≤ δ+s at hh
        linarith
      exact htri.trans ((hirschTaper_le_tail hk hL (le_of_not_ge hs)).trans
        ((mul_le_mul_of_nonneg_left hgap hk.le).trans hcoef))
  obtain ⟨p,hp⟩ := best_labeling A B
  let x := labels A
  let y := relabel p (labels B)
  let c := center T A
  let d := relabel p (center T B)
  have hd : forgetLabels d = T := (forget_relabel p _).trans (forget_center T B)
  have hs : dist x c = s := center_dist T A
  have ht' : dist y d = t := (LinearIsometryEquiv.dist_map _ _ _).trans (center_dist T B)
  have hδ : dist x y = δ := hp.symm
  by_cases hcent : c = d
  · have hleft : forgetLabels (tapered r k d y) = retract r k T B := by
      dsimp only [d,y]
      rw [← tapered_relabel,forget_relabel]; rfl
    have hh := hirschRadial_uniform hr hk hk' he (x := x-c) (y := y-c)
      (Or.inr (show r+ε ≤ ‖y-c‖ by rw [← dist_eq_norm,hcent,ht']; exact htr))
    have hv := forget_dist (tapered r k c x) (tapered r k d y)
    rw [hleft] at hv
    change matchingDist (retract r k T A) (retract r k T B) ≤ _ at hv
    rw [← hcent,tapered,tapered,dist_add_left] at hv
    rw [dist_sub_right,hδ] at hh
    exact hv.trans hh
  · have hc := center_gap hg (forget_center T A) hd hcent
    have hcd := dist_triangle c x d
    have hxd := dist_triangle x y d
    rw [dist_comm c x,hs] at hcd
    rw [hδ,ht'] at hxd
    have hsL : s ≤ L := hst.trans (le_of_not_ge ht)
    have ha := hirschTaper_le_tail hk hL hsL
    have hb := hirschTaper_le_tail hk hL (le_of_not_ge ht)
    have hsum : (L-s)+(L-t) ≤ δ := by linarith
    apply le_trans _ hcoef
    nlinarith only [htri,ha,hb,mul_le_mul_of_nonneg_left hsum hk.le]

private theorem retract_strict {r k L D : ℝ} (hr : 0 < r) (hk : 0 < k) (hk' : k < 1)
    (hL : r = k*(L-r)) (hrL : r < L) (hLD : 2*L < D)
    (T : Sym E Q) (hg : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → D ≤ dist a b)
    (A B : Sym E Q) (hne : A ≠ B) (hout : r < matchingDist A T ∨ r < matchingDist B T) :
    matchingDist (retract r k T A) (retract r k T B) < matchingDist A B := by
  let ε := max (matchingDist A T) (matchingDist B T)-r
  have he : 0 < ε := sub_pos.mpr (lt_max_iff.mpr hout)
  have ho : r+ε ≤ matchingDist A T ∨ r+ε ≤ matchingDist B T := by
    rw [← le_max_iff]; dsimp [ε]; linarith
  have hh := retract_uniform he hr hk hk' hL hrL hLD T hg A B ho
  have hM0 : 0 ≤ max k (r/(r+ε)) := hk.le.trans (le_max_left _ _)
  have hM : max k (r/(r+ε)) < 1 :=
    max_lt hk' ((div_lt_one (by linarith)).mpr (by linarith))
  have hc : Real.sqrt (max k (r/(r+ε))) < 1 := by nlinarith [Real.sq_sqrt hM0]
  have hd : 0 < matchingDist A B := lt_of_le_of_ne (matching_nonneg A B)
    (fun h => hne (eq_of_matchingDist_zero h.symm))
  exact hh.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hc hd)

omit [InnerProductSpace ℝ E] in
private theorem exists_support_gap {s : ℝ} (T : Sym E Q)
    (hg : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → s < dist a b) :
    ∃ D : ℝ, s < D ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → D ≤ dist a b := by
  by_cases hp : ∃ a ∈ T, ∃ b ∈ T, a ≠ b
  · exact ⟨_, lt_hirschSeparation_of_pairwise hp hg,
      fun _ ha _ hb hn => hirschSeparation_le_dist ha hb hn⟩
  · exact ⟨s+1, by linarith, fun a ha b hb hn => (hp ⟨a,ha,b,hb,hn⟩).elim⟩

/-- Corrected small-ball retraction. A common lower bound D for the distances between
distinct support points accommodates the infinite separation convention at a collapsed
center as well. The image bound and fixed-point assertion give the retraction; the last
two assertions give nonexpansiveness and the precise strict inequality. -/
theorem dls_hirsch_small_ball_retraction {r D : ℝ} (hr : 0 < r) (hD : 4*r < D)
    (T : Sym E Q) (hg : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → D ≤ dist a b) :
    ∃ θ : Sym E Q → Sym E Q,
      (∀ S, matchingDist (θ S) T ≤ r) ∧ (∀ S, matchingDist S T ≤ r → θ S = S) ∧
      (∀ A B, matchingDist (θ A) (θ B) ≤ matchingDist A B) ∧
      ∀ A B, A ≠ B → (r < matchingDist A T ∨ r < matchingDist B T) →
        matchingDist (θ A) (θ B) < matchingDist A B := by
  let L := r + D/4
  let k := r/(L-r)
  have hrL : r < L := by dsimp [L]; linarith
  have hLD : 2*L < D := by dsimp [L]; linarith
  have hk : 0 < k := div_pos hr (sub_pos.mpr hrL)
  have hk' : k < 1 := (div_lt_one (sub_pos.mpr hrL)).mpr (by dsimp [L]; linarith)
  have hL : r = k*(L-r) := (div_mul_cancel₀ _ (sub_ne_zero.mpr hrL.ne')).symm
  let θ := retract r k T
  have hfix := retract_fixed (k := k) (r := r) T
  have hstrict := retract_strict hr hk hk' hL hrL hLD T hg
  refine ⟨θ, fun S => (retract_bound hr hk T S).trans
    (hirschTaper_bounds hr hk (matching_nonneg S T)).2.2,
    hfix, ?_, hstrict⟩
  intro A B
  by_cases he : A = B
  · simp [he,matchingDist_self]
  by_cases h : r < matchingDist A T ∨ r < matchingDist B T
  · exact (hstrict A B he h).le
  push Not at h
  rw [show θ A = A from hfix A h.1, show θ B = B from hfix B h.2]

/-- Hirsch's exact finite-separation hypothesis, with the necessary distinct-input
condition in B.5(ii). -/
theorem hirsch_b5_corrected {r : ℝ} (T : Sym E Q) (hr : 0 < 4*r)
    (hsep : 4*r < hirschSeparation T) :
    ∃ θ : Sym E Q → Sym E Q,
      (∀ S, matchingDist (θ S) T ≤ r) ∧ (∀ S, matchingDist S T ≤ r → θ S = S) ∧
      (∀ A B, matchingDist (θ A) (θ B) ≤ matchingDist A B) ∧
      ∀ A B, A ≠ B → r < matchingDist A T → matchingDist (θ A) (θ B) < matchingDist A B := by
  obtain ⟨θ,h₁,h₂,h₃,h₄⟩ := dls_hirsch_small_ball_retraction (by linarith : 0 < r) hsep T
    (fun _ ha _ hb hn => hirschSeparation_le_dist ha hb hn)
  exact ⟨θ,h₁,h₂,h₃, fun A B hn h => h₄ A B hn (Or.inl h)⟩

/-- The corrected statement of De Lellis–Spadaro, Lemma 3.7. Pairwise separation
expresses the authors' infinite separation convention when T is collapsed. The case
of the closed ball of radius zero is included. -/
theorem dls_lemma_3_7_corrected {r : ℝ} (hr : 0 ≤ r) (T : Sym E Q)
    (hg : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 4*r < dist a b) :
    ∃ θ : Sym E Q → Sym E Q,
      (∀ S, matchingDist (θ S) T ≤ r) ∧ (∀ S, matchingDist S T ≤ r → θ S = S) ∧
      (∀ A B, matchingDist (θ A) (θ B) ≤ matchingDist A B) ∧
      ∀ A B, A ≠ B → r < matchingDist A T → matchingDist (θ A) (θ B) < matchingDist A B := by
  rcases hr.eq_or_lt with rfl | hr
  · refine ⟨fun _ => T, by simp [matchingDist_self], ?_, ?_, ?_⟩
    · intro S hs
      exact (eq_of_matchingDist_zero (le_antisymm hs (matching_nonneg S T))).symm
    · intro A B
      exact (matchingDist_self T) ▸ matching_nonneg A B
    · intro A B hn _
      rw [matchingDist_self]
      exact lt_of_le_of_ne (matching_nonneg A B) (fun h => hn (eq_of_matchingDist_zero h.symm))
  obtain ⟨D,hD,hpair⟩ := exists_support_gap T hg
  obtain ⟨θ,h₁,h₂,h₃,h₄⟩ := dls_hirsch_small_ball_retraction hr hD T hpair
  exact ⟨θ,h₁,h₂,h₃,fun A B hn h => h₄ A B hn (Or.inl h)⟩

omit [InnerProductSpace ℝ E] in
/-- Identification of the one-sheet matching distance with the ordinary distance. -/
theorem matchingDist_one_replicate (a b : E) :
    matchingDist (Sym.replicate 1 a) (Sym.replicate 1 b) = dist a b := by
  have h (v : E) (i : Fin 1) : sheets (Sym.replicate 1 v) i = v := by
    have hm : sheets (Sym.replicate 1 v) i ∈ Sym.replicate 1 v := by
      change sheets (Sym.replicate 1 v) i ∈ (Sym.replicate 1 v).val
      rw [← ofFn_sheets]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (Sym.mem_replicate.mp hm).2
  obtain ⟨p,hp⟩ := matchingDist_attained (Sym.replicate 1 a) (Sym.replicate 1 b)
  simpa [h,Real.sqrt_sq dist_nonneg] using hp

/-- Read literally, Lemma 3.7(i) cannot hold even for a noncollapsed
two-sheet center. Taking the two outside inputs equal would give 0 < 0. -/
theorem dls_lemma_3_7_diagonal_counterexample :
    ∃ (T : Sym ℝ 2) (r : ℝ), 0 < r ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → 4*r < dist a b) ∧
      ¬ ∃ θ : Sym ℝ 2 → Sym ℝ 2, ∀ A B, r < matchingDist A T →
        matchingDist (θ A) (θ B) < matchingDist A B := by
  obtain ⟨T,r,hr,hsep,hbad⟩ := hirsch_lemma_b5_diagonal_counterexample
  exact ⟨T,r,by linarith,fun _ ha _ hb hn =>
    hsep.trans_le (hirschSeparation_le_dist ha hb hn),hbad⟩

/-- The failure of the published annular formula on distinct unordered configurations.
The center has one sheet at zero, and both input radii lie strictly between one and two. -/
theorem dls_lemma_3_7_published_map_counterexample :
    let C := Sym.replicate 1 (0 : ℝ)
    let A := Sym.replicate 1 (5/4 : ℝ)
    let B := Sym.replicate 1 (7/4 : ℝ)
    let θ := fun x : ℝ => Sym.replicate 1 (((2 - dist x 0)/dist x 0)*x)
    1 < matchingDist A C ∧ matchingDist A C < matchingDist B C ∧ matchingDist B C < 2 ∧
      A ≠ B ∧ matchingDist (θ (5/4)) (θ (7/4)) = matchingDist A B := by
  dsimp only
  simp only [matchingDist_one_replicate]
  norm_num [Real.dist_eq]
  intro h
  have he := congrArg (fun S => matchingDist S (Sym.replicate 1 (0 : ℝ))) h
  norm_num [matchingDist_one_replicate,Real.dist_eq] at he

/-- A pair of optimal labels always exists, including at collisions. -/
theorem exists_optimal_labels (S T : Sym E Q) :
    ∃ x c : PiLp 2 (fun _ : Fin Q => E),
      forgetLabels x = S ∧ forgetLabels c = T ∧ dist x c = matchingDist S T :=
  ⟨labels S, center T S, forget_labels S, forget_center T S, center_dist T S⟩

/-- Simultaneous optimal labels for the ball in the DLS erratum, §2.1,
equation (5). The vectors whose norms are the distances to T are the
*centered* labels x − c and y − c. This uses the authors' 4ρ separation;
the uniform estimate below avoids this requirement by handling distinct
labelings of the center separately. -/
theorem dls_erratum_common_labels {ρ : ℝ} (T : Sym E Q)
    (hsep : ENNReal.ofReal (4*ρ) < dlsSeparation T) {A B : Sym E Q}
    (hA : matchingDist A T ≤ ρ) (hB : matchingDist B T ≤ ρ) :
    ∃ x y c : PiLp 2 (fun _ : Fin Q => E),
      forgetLabels x = A ∧ forgetLabels y = B ∧ forgetLabels c = T ∧
      ‖x-c‖ = matchingDist A T ∧ ‖y-c‖ = matchingDist B T ∧
      ‖(x-c) - (y-c)‖ = matchingDist A B := by
  obtain ⟨D,hD,hg⟩ := exists_support_gap T ((ofReal_lt_dlsSeparation_iff T).mp hsep)
  obtain ⟨p,hp⟩ := best_labeling A B
  let x := labels A
  let y := relabel p (labels B)
  let c := center T A
  let d := relabel p (center T B)
  have hd : forgetLabels d = T := (forget_relabel p _).trans (forget_center T B)
  have hx : dist x c = matchingDist A T := center_dist T A
  have hy : dist y d = matchingDist B T :=
    (LinearIsometryEquiv.dist_map _ _ _).trans (center_dist T B)
  have hxy : dist x y = matchingDist A B := hp.symm
  have hcd : c = d := by
    by_contra hne
    have hdist := center_gap hg (forget_center T A) hd hne
    have h₁ := dist_triangle c x d
    have h₂ := dist_triangle x y d
    have h₃ := matchingDist_triangle A T B
    rw [dist_comm c x, hx] at h₁
    rw [hxy, hy] at h₂
    rw [matchingDist_comm T B] at h₃
    linarith
  refine ⟨x,y,c,forget_labels A,(forget_relabel p _).trans (forget_labels B),
    forget_center T A,?_,?_,?_⟩
  · rw [← dist_eq_norm, hx]
  · rw [← dist_eq_norm, hcd, hy]
  · rw [← dist_eq_norm, dist_sub_right, hxy]

/-- Formula (2) and (b′) in the authors' erratum for DLS, §2.1. Use any
taper radius ρ strictly between 2r and half of the separation of
distinct support points. The formula holds for every optimal labeling.
The construction is independent of ε and the contraction includes the
interface G(S,T) = r+ε and pairs of equal inputs. -/
theorem dls_erratum_formula {r ρ : ℝ} (hr : 0 < r) (hρ : 2*r < ρ)
    (T : Sym E Q) (hgap : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 2*ρ < dist a b) :
    ∃ θ : Sym E Q → Sym E Q,
      (∀ S, matchingDist (θ S) T ≤ r) ∧ (∀ S, matchingDist S T ≤ r → θ S = S) ∧
      (∀ S, ρ ≤ matchingDist S T → θ S = T) ∧
      (∀ S, r ≤ matchingDist S T → matchingDist S T ≤ ρ →
        ∀ x c : PiLp 2 (fun _ : Fin Q => E),
          forgetLabels x = S → forgetLabels c = T → dist x c = matchingDist S T →
          θ S = forgetLabels (c + ((ρ - matchingDist S T) /
            ((ρ/r - 1) * matchingDist S T)) • (x-c))) ∧
      (∀ A B, matchingDist (θ A) (θ B) ≤ matchingDist A B) ∧
      ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ A B,
        r+ε ≤ matchingDist A T → matchingDist (θ A) (θ B) ≤ (1-δ)*matchingDist A B := by
  let k := r/(ρ-r)
  let θ := retract r k T
  have hk : 0 < k := div_pos hr (by linarith)
  have hk' : k < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hL : r = k*(ρ-r) := (div_mul_cancel₀ _ (by linarith)).symm
  obtain ⟨D,hD,hg⟩ := exists_support_gap T hgap
  have hfix := retract_fixed (k := k) (r := r) T
  refine ⟨θ, fun S => (retract_bound hr hk T S).trans (hirschTaper_bounds hr hk (matching_nonneg S T)).2.2,
    hfix,?_,?_,?_,?_⟩
  · intro S hS
    apply eq_of_matchingDist_zero
    have hh := retract_bound hr hk T S
    rw [hirschTaper_zero hk hL (by linarith) hS] at hh
    exact le_antisymm hh (matching_nonneg _ _)
  · intro S hs hs' x c hx hc hxc
    -- Once x is fixed, two different optimal centers would be at most 2ρ apart.
    obtain ⟨p,hp⟩ := enumeration_perm (a := x.ofLp) (b := sheets S)
      ((congrArg Subtype.val hx).trans (ofFn_sheets S).symm)
    have hpx : relabel p (labels S) = x := WithLp.ofLp_injective 2 hp
    have hpc : relabel p (center T S) = c := by
      by_contra hne
      have hsep := center_gap hg ((forget_relabel p _).trans (forget_center T S)) hc hne
      have hd : dist x (relabel p (center T S)) = matchingDist S T := by
        rw [← hpx, LinearIsometryEquiv.dist_map, center_dist]
      have htri := dist_triangle (relabel p (center T S)) x c
      rw [dist_comm _ x, hd, hxc] at htri
      linarith
    have h : ‖x-c‖ = matchingDist S T := (dist_eq_norm _ _).symm.trans hxc
    dsimp only [θ, retract, k]
    rw [← forget_relabel p, tapered_relabel, hpx, hpc, tapered,
      hirschRadial_erratum_annulus hr hρ _ (h.symm ▸ hs) (h.symm ▸ hs'), h]
  · intro A B
    by_cases hn : A = B
    · simp [hn,matchingDist_self]
    by_cases ho : r < matchingDist A T ∨ r < matchingDist B T
    · exact (retract_strict hr hk hk' hL (by linarith) hD
        T hg A B hn ho).le
    push Not at ho
    rw [show θ A = A from hfix A ho.1,show θ B = B from hfix B ho.2]
  · intro ε he
    let C := Real.sqrt (max k (r/(r+ε)))
    have hM0 : 0 ≤ max k (r/(r+ε)) := hk.le.trans (le_max_left _ _)
    have hM : max k (r/(r+ε)) < 1 := max_lt hk' ((div_lt_one (by linarith)).mpr (by linarith))
    have hc : C < 1 := by dsimp [C]; nlinarith [Real.sq_sqrt hM0]
    refine ⟨1-C,by linarith,?_⟩
    intro A B hA
    rw [sub_sub_cancel]
    exact retract_uniform he hr hk hk' hL (by linarith) hD T hg A B (Or.inl hA)

/-- Formula (2) and (b′) in the authors' erratum for DLS, §2.1. Use any
taper radius ρ strictly between 2r and a quarter of the separation of
distinct support points. The construction is independent of ε. Its uniform
contraction includes the interface G(S,T)=r+ε and pairs of equal inputs. -/
theorem dls_erratum_uniform_retraction {r ρ : ℝ} (hr : 0 < r) (hρ : 2*r < ρ)
    (T : Sym E Q) (hgap : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 4*ρ < dist a b) :
    ∃ θ : Sym E Q → Sym E Q,
      (∀ S, matchingDist (θ S) T ≤ r) ∧ (∀ S, matchingDist S T ≤ r → θ S = S) ∧
      (∀ S, ρ ≤ matchingDist S T → θ S = T) ∧
      (∀ A B, matchingDist (θ A) (θ B) ≤ matchingDist A B) ∧
      ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ A B,
        r+ε ≤ matchingDist A T → matchingDist (θ A) (θ B) ≤ (1-δ)*matchingDist A B := by
  obtain ⟨θ,h₁,h₂,h₃,_,h₄,h₅⟩ := dls_erratum_formula hr hρ T
    (fun a ha b hb hn => lt_trans (by linarith : 2*ρ < 4*ρ) (hgap a ha b hb hn))
  exact ⟨θ,h₁,h₂,h₃,h₄,h₅⟩

/-- Uniform version of corrected Lemma 3.7 under the original separation
hypothesis 4r < s(T). The same map works for every ε. This strengthens the
8r < s(T) hypothesis in the authors’ erratum. -/
theorem dls_lemma_3_7_uniform {r : ℝ} (hr : 0 < r) (T : Sym E Q)
    (hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 4*r < dist a b) :
    ∃ θ : Sym E Q → Sym E Q, (∀ S, matchingDist (θ S) T ≤ r) ∧
      (∀ S, matchingDist S T ≤ r → θ S = S) ∧
      (∀ A B, matchingDist (θ A) (θ B) ≤ matchingDist A B) ∧
      ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ A B,
        r+ε ≤ matchingDist A T → matchingDist (θ A) (θ B) ≤ (1-δ)*matchingDist A B := by
  obtain ⟨D,hD,hg⟩ := exists_support_gap T hsep
  let ρ := r + D/4
  have hρ : 2*r < ρ := by dsimp [ρ]; linarith
  have hρD : 2*ρ < D := by dsimp [ρ]; linarith
  obtain ⟨θ,h₁,h₂,_,_,h₃,h₄⟩ := dls_erratum_formula hr hρ T
    (fun a ha b hb hn => hρD.trans_le (hg a ha b hb hn))
  exact ⟨θ,h₁,h₂,h₃,h₄⟩

/-- Uniform retraction with the DLS extended-real separation of Definition 3.4. -/
theorem dls_lemma_3_7_uniform_of_separation {r : ℝ} (hr : 0 < r) (T : Sym E Q)
    (hsep : ENNReal.ofReal (4*r) < dlsSeparation T) :
    ∃ θ : Sym E Q → Sym E Q, (∀ S, matchingDist (θ S) T ≤ r) ∧
      (∀ S, matchingDist S T ≤ r → θ S = S) ∧
      (∀ A B, matchingDist (θ A) (θ B) ≤ matchingDist A B) ∧
      ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ A B,
        r+ε ≤ matchingDist A T → matchingDist (θ A) (θ B) ≤ (1-δ)*matchingDist A B := by
  exact dls_lemma_3_7_uniform hr T ((ofReal_lt_dlsSeparation_iff T).mp hsep)

/-- Under the separation hypothesis 8r < s(T) of the published correction,
there exists a single small-ball retraction satisfying (b′) for every ε. -/
theorem dls_erratum_b_prime {r : ℝ} (hr : 0 < r) (T : Sym E Q)
    (hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 8*r < dist a b) :
    ∃ θ : Sym E Q → Sym E Q, (∀ S, matchingDist (θ S) T ≤ r) ∧
      (∀ S, matchingDist S T ≤ r → θ S = S) ∧
      (∀ A B, matchingDist (θ A) (θ B) ≤ matchingDist A B) ∧
      ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ A B,
        r+ε ≤ matchingDist A T → matchingDist (θ A) (θ B) ≤ (1-δ)*matchingDist A B := by
  obtain ⟨D,hD,hg⟩ := exists_support_gap T hsep
  let ρ := r + D/8
  have hρ : 2*r < ρ := by dsimp [ρ]; linarith
  have hρD : 4*ρ < D := by dsimp [ρ]; linarith
  obtain ⟨θ,h₁,h₂,_,h₃,h₄⟩ := dls_erratum_uniform_retraction hr hρ T
    (fun a ha b hb hn => hρD.trans_le (hg a ha b hb hn))
  exact ⟨θ,h₁,h₂,h₃,h₄⟩

end LeanGeometry.QValued
