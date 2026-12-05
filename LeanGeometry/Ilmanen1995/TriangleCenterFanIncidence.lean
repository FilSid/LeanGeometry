module

import all LeanGeometry.Ilmanen1995.AffineTriangleCenterFan
public import LeanGeometry.Ilmanen1995.NativeTriangleCenterFan
import all LeanGeometry.Ilmanen1995.PlanarMeshVertexFan

/-! # Exact consecutive ridge incidence of the independently refined center fan -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "I" => Icc (0 : ℝ) 1

private theorem referenceEdge_injective (i : Fin 3) :
    Injective (coordinateTriangleEdge i) := by
  fin_cases i
  · intro s t h
    exact congrArg Prod.fst h
  · intro s t h
    exact congrArg Prod.snd h
  · intro s t h
    have he : 1-s=1-t := congrArg Prod.snd h
    linarith

private theorem different_referenceEdges_meet {i k : Fin 3} (hne : i ≠ k)
    {s t : ℝ} (he : coordinateTriangleEdge i s = coordinateTriangleEdge k t) :
    (finRotate 3 i = k ∧ s = 1 ∧ t = 0) ∨ (finRotate 3 k = i ∧ t = 1 ∧ s = 0) := by
  fin_cases i <;> fin_cases k
  all_goals
    norm_num [coordinateTriangleEdge,show finRotate 3 (0 : Fin 3) = 1 from rfl,
      show finRotate 3 (1 : Fin 3) = 2 from rfl,show finRotate 3 (2 : Fin 3) = 0 from rfl] at *
  all_goals exact ⟨by linarith [he.1,he.2],by linarith [he.1,he.2]⟩

private theorem successor_endpoint (n : Fin 3 → ℕ) (hn : ∀ i, 0 < n i)
    (p : ∀ i, Fin (n i+1) → ℝ) (h₀ : ∀ i, p i 0 = 0)
    (h₁ : ∀ i, p i (Fin.last (n i)) = 1) (j : Σ i, Fin (n i)) :
    let k := refinedChordSuccessor (finRotate 3) n hn j
    coordinateTriangleEdge j.1 (p j.1 j.2.succ) =
      coordinateTriangleEdge k.1 (p k.1 k.2.castSucc) := by
  intro k
  let w : Fin 3 → Plane := ![(0,0),(1,0),(0,1)]
  have hEdge (i t) : coordinateTriangleEdge i t = lineMap (w i) (w (finRotate 3 i)) t := by
    fin_cases i <;> ext <;> simp [w,coordinateTriangleEdge,lineMap_apply_module,smul_eq_mul]
  simpa only [k,hEdge] using refinedChordSuccessor_endpoints (finRotate 3) w n hn p h₀ h₁ j

/-- Distinct refined outer sides can touch only at the shared endpoint
of two consecutive children, with the actual cyclic orientation. -/
public theorem refinedTriangleBoundary_contact
    (n : Fin 3 → ℕ) (hn : ∀ i, 0 < n i) (p : ∀ i, Fin (n i+1) → ℝ)
    (hp : ∀ i, StrictMono (p i)) (h₀ : ∀ i, p i 0 = 0) (h₁ : ∀ i, p i (Fin.last (n i)) = 1) :
    let Child := Σ i : Fin 3, Fin (n i)
    let u (j : Child) := coordinateTriangleEdge j.1 (p j.1 j.2.castSucc)
    let v (j : Child) := coordinateTriangleEdge j.1 (p j.1 j.2.succ)
    let next := refinedChordSuccessor (finRotate 3) n hn
    ∀ {j k : Child} {z : Plane}, j ≠ k →
      z ∈ segment ℝ (u j) (v j) → z ∈ segment ℝ (u k) (v k) →
      (next j = k ∧ z = v j) ∨ (next k = j ∧ z = v k) := by
  intro Child u v next j k z hne hj hk
  have hsegment (e : Child) : segment ℝ (u e) (v e) =
      coordinateTriangleEdge e.1 '' Icc (p e.1 e.2.castSucc) (p e.1 e.2.succ) :=
    edge_subsegment _ ((hp e.1).monotone (Fin.castSucc_le_succ e.2))
  have hpI (i) (j : Fin (n i+1)) : p i j ∈ I :=
    ⟨h₀ i ▸ (hp i).monotone (Fin.zero_le j),h₁ i ▸ (hp i).monotone (Fin.le_last j)⟩
  obtain ⟨s,hs,hsz⟩ := hsegment j ▸ hj
  obtain ⟨t,ht,htz⟩ := hsegment k ▸ hk
  have he := hsz.trans htz.symm
  have hsame (i : Fin 3) (j k : Fin (n i)) (hjk : j < k) (s : ℝ)
      (hs : s ∈ Icc (p i j.castSucc) (p i j.succ))
      (ht : s ∈ Icc (p i k.castSucc) (p i k.succ)) :
      next ⟨i,j⟩ = ⟨i,k⟩ ∧ coordinateTriangleEdge i s = v ⟨i,j⟩ := by
    have hle : j.succ ≤ k.castSucc := Nat.succ_le_of_lt hjk
    have hp' := (hp i).monotone hle
    have heq : s = p i j.succ := hs.2.antisymm (hp'.trans ht.1)
    have hends : j.succ = k.castSucc := (hp i).injective (hp'.antisymm (ht.1.trans hs.2))
    have hRank : j.val+1 = k.val := congrArg Fin.val hends
    have hlt : j.val+1 < n i := hRank.symm ▸ k.isLt
    refine ⟨?_,congrArg (coordinateTriangleEdge i) heq⟩
    change refinedChordSuccessor (finRotate 3) n hn ⟨i,j⟩ = ⟨i,k⟩
    rw [refinedChordSuccessor_apply,dite_eq_left hlt]
    exact congrArg (Sigma.mk i) (Fin.ext hRank)
  have hcross (j k : Child) (e : finRotate 3 j.1 = k.1)
      (hs : (1 : ℝ) ∈ Icc (p j.1 j.2.castSucc) (p j.1 j.2.succ))
      (ht : (0 : ℝ) ∈ Icc (p k.1 k.2.castSucc) (p k.1 k.2.succ)) :
      next j = k ∧ coordinateTriangleEdge j.1 1 = v j := by
    have hEnd : p j.1 j.2.succ = 1 := (hpI j.1 j.2.succ).2.antisymm hs.2
    have hStart : p k.1 k.2.castSucc = 0 := ht.1.antisymm (hpI k.1 k.2.castSucc).1
    have hJ : j.2.succ = Fin.last (n j.1) := (hp j.1).injective (hEnd.trans (h₁ _).symm)
    have hK : k.2.castSucc = 0 := (hp k.1).injective (hStart.trans (h₀ _).symm)
    have hJ' : j.2.val+1 = n j.1 := congrArg Fin.val hJ
    have hK' : k.2.val = 0 := congrArg Fin.val hK
    refine ⟨?_,congrArg (coordinateTriangleEdge j.1) hEnd.symm⟩
    change refinedChordSuccessor (finRotate 3) n hn ⟨j.1,j.2⟩ = k
    rw [refinedChordSuccessor_apply,dite_eq_right (by rw [hJ']; exact lt_irrefl _)]
    exact Sigma.ext e ((Fin.heq_ext_iff (congrArg n e)).mpr (show (0 : ℕ) = k.2.val from hK'.symm))
  rcases j with ⟨i,j⟩
  rcases k with ⟨k,k'⟩
  by_cases h : i = k
  · subst k
    have hst : s = t := referenceEdge_injective i he
    subst t
    rcases lt_or_gt_of_ne (show j ≠ k' from fun he ↦ hne (congrArg (Sigma.mk i) he)) with h | h
    · obtain ⟨hN,hZ⟩ := hsame i j k' h s hs ht
      exact Or.inl ⟨hN,hsz.symm.trans hZ⟩
    · obtain ⟨hN,hZ⟩ := hsame i k' j h s ht hs
      exact Or.inr ⟨hN,hsz.symm.trans hZ⟩
  · rcases different_referenceEdges_meet h he with ⟨h,s_eq,t_eq⟩ | ⟨h,t_eq,s_eq⟩
    · obtain ⟨hN,hZ⟩ := hcross ⟨i,j⟩ ⟨k,k'⟩ h (s_eq ▸ hs) (t_eq ▸ ht)
      exact Or.inl ⟨hN,hsz.symm.trans ((congrArg (coordinateTriangleEdge i) s_eq).trans hZ)⟩
    · obtain ⟨hN,hZ⟩ := hcross ⟨k,k'⟩ ⟨i,j⟩ h (t_eq ▸ ht) (s_eq ▸ hs)
      exact Or.inr ⟨hN,htz.symm.trans ((congrArg (coordinateTriangleEdge k) t_eq).trans hZ)⟩

/-- Two distinct child triangles meet on their complete common radial
edge if and only if their ordered outside edges are consecutive.
Otherwise the intersection consists of the center alone. This is in the
physical plane of the arbitrary positively oriented parent triangle. -/
public theorem planarTriangle_centerFan_inter
    (V : Fin 3 → Plane) (hV : 0 < planarEdgeCross (V 1-V 0) (V 2-V 0))
    (w : Plane) (hx : 0 < w.1) (hy : 0 < w.2) (hxy : w.1+w.2 < 1)
    (n : Fin 3 → ℕ) (hn : ∀ i, 0 < n i) (p : ∀ i, Fin (n i+1) → ℝ)
    (hp : ∀ i, StrictMono (p i)) (h₀ : ∀ i, p i 0 = 0) (h₁ : ∀ i, p i (Fin.last (n i)) = 1) :
    let P := planarMeshTriangle V
    let c := P w
    let Child := Σ i : Fin 3, Fin (n i)
    let u (j : Child) := P (coordinateTriangleEdge j.1 (p j.1 j.2.castSucc))
    let v (j : Child) := P (coordinateTriangleEdge j.1 (p j.1 j.2.succ))
    let next := refinedChordSuccessor (finRotate 3) n hn
    let A (j : Child) := planarMeshTriangle ![c,u j,v j]
    ∀ j k, j ≠ k → A j '' Δ ∩ A k '' Δ =
      if next j = k then segment ℝ c (v j)
      else if next k = j then segment ℝ c (v k) else {c} := by
  intro P c Child u v next A j k hne
  classical
  let D := planarMeshTriangleLinear V
  let E : Plane →ᵃ[ℝ] Plane := AffineMap.const ℝ Plane (V 0) + D.toLinearMap.toAffineMap
  have hE : (E : Plane → Plane) = P := rfl
  have hP : Injective P := (planarMeshTriangleHomeomorph V hV).injective
  have hSeg (a b : Plane) : P '' segment ℝ a b = segment ℝ (P a) (P b) := hE ▸ image_segment ℝ E a b
  let l (j : Child) := coordinateTriangleEdge j.1 (p j.1 j.2.castSucc)
  let r (j : Child) := coordinateTriangleEdge j.1 (p j.1 j.2.succ)
  have hContact {j k : Child} {z : Plane} (hne : j ≠ k)
      (hj : z ∈ segment ℝ (u j) (v j)) (hk : z ∈ segment ℝ (u k) (v k)) :
      (next j = k ∧ z = v j) ∨ (next k = j ∧ z = v k) := by
    have hj' : z ∈ P '' segment ℝ (l j) (r j) := (hSeg _ _).symm ▸ hj
    have hk' : z ∈ P '' segment ℝ (l k) (r k) := (hSeg _ _).symm ▸ hk
    obtain ⟨q,hq,rfl⟩ := hj'
    obtain ⟨q',hq',he⟩ := hk'
    have hqEq := hP he
    subst q'
    have h := refinedTriangleBoundary_contact n hn p hp h₀ h₁ hne hq hq'
    exact h.imp (fun h ↦ ⟨h.1,congrArg P h.2⟩) (fun h ↦ ⟨h.1,congrArg P h.2⟩)
  have hJoin (j : Child) : v j = u (next j) :=
    congrArg P (successor_endpoint n hn p h₀ h₁ j)
  have hNoTwo (j : Child) : next (next j) ≠ j :=
    (refinedChordSuccessor_no_short_cycle (finRotate 3) n hn
      (by decide) j).2
  have hMeet := (planarTriangle_centerFan V hV w hx hy hxy n hn p hp h₀ h₁).2.2.2.2 j k
  rw [hMeet]
  have hRay {a b : Child} (hab : a ≠ b) (h : next a = b) :
      segment ℝ (u a) (v a) ∩ segment ℝ (u b) (v b) = {v a} := by
    apply subset_antisymm
    · rintro z ⟨ha,hb⟩
      rcases hContact hab ha hb with h' | h'
      · exact h'.2
      · exact False.elim (hNoTwo a (h ▸ h'.1))
    · intro z hz
      obtain rfl : z = v a := hz
      exact ⟨right_mem_segment ℝ _ _,(hJoin a).symm ▸ h.symm ▸ left_mem_segment ℝ (u b) (v b)⟩
  by_cases h1 : next j = k
  · rw [ite_eq_left h1,hRay hne h1]
    simpa only [biUnion_singleton] using insert_eq_of_mem (left_mem_segment ℝ c (v j))
  · by_cases h2 : next k = j
    · rw [ite_eq_right h1,ite_eq_left h2,inter_comm _,hRay hne.symm h2]
      simpa only [biUnion_singleton] using insert_eq_of_mem (left_mem_segment ℝ c (v k))
    · rw [ite_eq_right h1,ite_eq_right h2]
      have h : segment ℝ (u j) (v j) ∩ segment ℝ (u k) (v k) = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun _ h ↦ (hContact hne h.1 h.2).elim
          (fun h ↦ h1 h.1) (fun h ↦ h2 h.1))
      rw [h]
      simp [c,P]

end LeanGeometry.Ilmanen1995
