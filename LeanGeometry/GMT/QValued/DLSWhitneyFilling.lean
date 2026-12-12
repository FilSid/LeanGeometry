module

public import LeanGeometry.GMT.QValued.DLSWhitneyFaces
import Mathlib.Tactic.Linarith

/-! # Filling finite faces of the Whitney nerve

DLS, Theorem 1.7, pp. 13–14. We use the cone homotopy to extend the
map on the boundary of each face. A single choice works for all finite
faces up to a fixed dimension, even for an infinite vertex set.
-/

public section
noncomputable section
namespace LeanGeometry.QValued.Whitney
open Set Metric
attribute [local instance] matchingMetric

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q n : ℕ} {s : Finset I} {C : ℝ} {f : I → Sym E Q} {F : (I → ℝ) → Sym E Q}

private theorem face_metric {u v : {w // Boundary s w}} {δ : ℝ} (hδ : 0 ≤ δ) :
    dist (fun i : s => u.val i.val) (fun i : s => v.val i.val) ≤ δ ↔
    ∀ i, |u.val i - v.val i| ≤ δ := by
  rw [dist_pi_le_iff hδ]
  constructor
  · intro h i
    by_cases hi : i ∈ s
    · exact Real.dist_eq _ _ ▸ h ⟨i,hi⟩
    · simpa [u.property.1.vanish i hi,v.property.1.vanish i hi] using hδ
  · intro h i
    rw [Real.dist_eq]
    exact h _

/-- A simultaneous choice of all interior values on one face. -/
private theorem fill_face (hQ : 0 < Q) (hn : 0 < n) (hF : Filling n C f F)
    (hs : s.card = n+1) :
    ∃ G : (I → ℝ) → Sym E Q, (∀ u, Boundary s u → G u = F u) ∧
      ∀ D : ℝ, 0 ≤ D → (∀ i ∈ s, ∀ j ∈ s, dist (f i) (f j) ≤ D) →
      ∀ u v, Face s u → Face s v → ∀ δ : ℝ, 0 ≤ δ → (∀ i, |u i - v i| ≤ δ) →
        dist (G u) (G v) ≤ 36 * (Q:ℝ)^2 * C * D * δ := by
  classical
  let X := {w // Boundary s w}
  let : PseudoMetricSpace X :=
    PseudoMetricSpace.induced (fun u : X => fun i : s => u.val i.val) inferInstance
  have hd (x y : X) : dist x y ≤ 1 :=
    (face_metric (u := x) (v := y) zero_le_one).mpr (x.property.1.dist_le_one y.property.1)
  let L := diam (f '' (s : Set I))
  have hL : 0 ≤ L := diam_nonneg
  have hs' : 1 < s.card := by omega
  have hC := hF.constant
  have hC0 : 0 ≤ C := by linarith
  have hLip (x y : X) : dist (F x.val) (F y.val) ≤ 3 * C * L * dist x y := by
    obtain ⟨a,ha,ha',hx⟩ := x.property.restrict hs
    obtain ⟨b,hb,hb',hy⟩ := y.property.restrict hs
    have hsub (i : I) (hi : i ∈ a ∨ i ∈ b) : f i ∈ f '' (s : Set I) :=
      mem_image_of_mem f (hi.elim (@ha i) (@hb i))
    exact hF.cross ha' hb' hx hy hL
      (fun i hi j hj => dist_le_diam_of_mem (s.finite_toSet.image f).isBounded
        (hsub i hi) (hsub j hj)) dist_nonneg
      ((face_metric (u := x) (v := y) (dist_nonneg (x := x) (y := y))).mp le_rfl)
  obtain ⟨w,hw⟩ := Boundary.nonempty hs'
  obtain ⟨H,hH,hHl⟩ := matching_cone_homotopy hQ (⟨w,hw⟩ : X) hd
    (by positivity : 0 ≤ 3*C*L) (fun x : X => F x.val) hLip
  choose z r hr he using fun u (hu : Face s u) => hu.direction hs'
  let G (u : I → ℝ) := if h : Face s u then H (z u h) (r u h) else F u
  have hG (u : I → ℝ) (hu : Face s u) : G u = H (z u hu) (r u hu) := by simp [G,hu]
  refine ⟨G,?_,?_⟩
  · intro u hu
    obtain ⟨h₁,h₂⟩ := hu.direction_self (z u hu.1).property (hr u hu.1) (he u hu.1)
    rw [hG u hu.1,h₂,hH,h₁]
  intro D hD hd' u v hu hv δ hδ h
  have hLD : L ≤ D := by
    apply diam_le_of_forall_dist_le hD
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    exact hd' i hi j hj
  obtain ⟨h₁,h₂⟩ := (z u hu).property.direction_dist (z v hv).property
    (hr u hu) (hr v hv) (he u hu) (he v hv) h
  have h₃ : r u hu * dist (z u hu) (z v hv) ≤ 2*δ := by
    rcases (hr u hu).eq_or_lt with hr' | hr'
    · rw [← hr',zero_mul]
      positivity
    rw [mul_comm,← le_div_iff₀ hr']
    change dist (fun i : s => (z u hu).val i.val) (fun i : s => (z v hv).val i.val) ≤ _
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq,le_div_iff₀ hr',mul_comm]
    exact h₂ i.val i.property
  rw [hG u hu,hG v hv]
  refine (hHl _ _ _ _ (hr u hu)).trans ?_
  have h₄ : r u hu * dist (z u hu) (z v hv) + 1 * |r u hu - r v hv| ≤ 3*δ := by
    linarith only [h₁,h₃]
  refine (mul_le_mul_of_nonneg_left h₄
    (by positivity : 0 ≤ 4 * (Q:ℝ)^2 * (3*C*L))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hLD (by positivity : 0 ≤ 36 * (Q:ℝ)^2 * C * δ)]



omit [InnerProductSpace ℝ E] in
private theorem initial_filling (f : I → Sym E Q) : ∃ F, Filling 1 1 f F := by
  classical
  let F (u : I → ℝ) := if h : ∃ i, u i = 1 then f h.choose else Sym.replicate Q 0
  have hF {s : Finset I} (u : I → ℝ) (hu : Face s u) : ∃ i ∈ s, F u = f i := by
    refine ⟨hu.peak.choose,hu.peak_mem hu.peak.choose_spec,?_⟩
    simp [F,hu.peak]
  refine ⟨F,le_rfl,?_,?_⟩
  · intro i
    obtain ⟨j,hj,h⟩ := hF (s := {i}) _ (vertex_face (Finset.mem_singleton_self i))
    rwa [Finset.mem_singleton.mp hj] at h
  intro s hs D hD _ u v hu hv δ hδ _
  obtain ⟨i,hi,h⟩ := hF _ hu
  obtain ⟨j,hj,h'⟩ := hF _ hv
  rw [h,h',Finset.card_le_one_iff.mp hs hi hj,dist_self]
  positivity

private theorem step_filling (hQ : 0 < Q) (hn : 0 < n) (hF : Filling n C f F) :
    ∃ G, Filling (n+1) (36 * (Q:ℝ)^2 * C) f G := by
  classical
  choose H hfix hLip using fun s (hs : s.card = n+1) => fill_face hQ hn hF (s := s) hs
  let A (u : I → ℝ) := ∃ s : Finset I, s.card = n+1 ∧ Face s u ∧ ∀ i ∈ s, u i ≠ 0
  let G (u : I → ℝ) := if h : A u then H h.choose h.choose_spec.1 u else F u
  have hsub (u : I → ℝ) (ha : A u) (s : Finset I) (hu : Face s u) : ha.choose ⊆ s := by
    intro i hi
    by_contra h
    exact ha.choose_spec.2.2 i hi (hu.vanish i h)
  have hprev (s : Finset I) (hs : s.card ≤ n) (u : I → ℝ) (hu : Face s u) :
      G u = F u := by
    have hna : ¬ A u := by
      intro ha
      have hc := Finset.card_le_card (hsub u ha s hu)
      rw [ha.choose_spec.1] at hc
      omega
    simp [G,hna]
  have hnew (s : Finset I) (hs : s.card = n+1) (u : I → ℝ) (hu : Face s u) :
      G u = H s hs u := by
    by_cases ha : A u
    · have he : ha.choose = s :=
        Finset.eq_of_subset_of_card_le (hsub u ha s hu) (by rw [ha.choose_spec.1,hs])
      subst s
      simp [G,ha]
    · have hb : Boundary s u := by
        refine ⟨hu,?_⟩
        by_contra! h
        exact ha ⟨s,hs,hu,h⟩
      simp [G,ha,hfix s hs u hb]
  have h₁ : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have h₂ : (1:ℝ) ≤ 36 * (Q:ℝ)^2 := by nlinarith
  have h₃ : C ≤ 36 * (Q:ℝ)^2 * C :=
    le_mul_of_one_le_left (by linarith [hF.constant]) h₂
  refine ⟨G,hF.constant.trans h₃,?_,?_⟩
  · intro i
    rw [hprev {i} (by simp; omega) _ (vertex_face (Finset.mem_singleton_self i)),
      hF.agrees]
  intro s hs D hD hd u v hu hv δ hδ h
  rcases Nat.eq_or_lt_of_le hs with h' | h'
  · rw [hnew s h' u hu,hnew s h' v hv]
    exact hLip s h' D hD hd u v hu hv δ hδ h
  · have hs' : s.card ≤ n := by omega
    rw [hprev s hs' u hu,hprev s hs' v hv]
    exact (hF.estimate s hs' D hD hd u v hu hv δ hδ h).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ hD) hδ)

/-- The extension constant for the nerve depends only on Q and its maximal
face size. No finiteness assumption on the total number of vertices or on
the dimension of the Hilbert target is needed. -/
theorem exists_filling (hQ : 0 < Q) (n : ℕ) (f : I → Sym E Q) :
    ∃ F, Filling (n+1) ((36 * (Q:ℝ)^2)^n) f F := by
  induction n with
  | zero => simpa using initial_filling f
  | succ n ih =>
    obtain ⟨F,hF⟩ := ih
    rw [pow_succ']
    exact step_filling hQ (by omega) hF

end LeanGeometry.QValued.Whitney
