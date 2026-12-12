module

public import LeanGeometry.GMT.QValued.DLSCubeHomotopy
import Mathlib.Tactic.Linarith

/-! # The cubical realization of a Whitney nerve

For DLS Theorem 1.7 we use weights with maximum one instead of a partition
with sum one. A face is parametrized by such weights supported on a fixed
finite set of vertices. Lipschitz estimates inside individual faces give
an estimate for arbitrary pairs using the diameter of their vertex data.
-/

public section
noncomputable section
namespace LeanGeometry.QValued.Whitney

variable {I Y : Type*} [PseudoMetricSpace Y] {s t : Finset I} {u v : I → ℝ} {n : ℕ}

/-- Nonnegative weights supported in a face, normalized by their largest entry. -/
structure Face (s : Finset I) (u : I → ℝ) : Prop where
  bound : ∀ i, u i ∈ Set.Icc (0:ℝ) 1
  peak : ∃ i, u i = 1
  vanish : ∀ i, i ∉ s → u i = 0

theorem Face.peak_mem (hu : Face s u) {i : I} (hi : u i = 1) : i ∈ s := by
  by_contra h
  have := hu.vanish i h
  linarith

/-- Vertex weights. -/
@[expose] def vertex (i : I) : I → ℝ := by
  classical
  exact fun j => if j = i then 1 else 0

theorem vertex_face {i : I} (hi : i ∈ s) : Face s (vertex i) := by
  classical
  refine ⟨?_,⟨i,by simp [vertex]⟩,?_⟩
  · intro j
    by_cases h : j = i <;> simp [vertex,h]
  · intro j hj
    simp [vertex, show j ≠ i from fun h => hj (h.symm ▸ hi)]

theorem Face.dist_le_one (hu : Face s u) (hv : Face t v) (i : I) : |u i - v i| ≤ 1 := by
  have h := hu.bound i
  have h' := hv.bound i
  rw [abs_le]
  constructor <;> linarith [h.1,h.2,h'.1,h'.2]

/-- A Lipschitz filling up to faces on n vertices. Its constant is multiplied
by the local diameter of the vertex values. -/
structure Filling (n : ℕ) (C : ℝ) (f : I → Y) (F : (I → ℝ) → Y) : Prop where
  constant : 1 ≤ C
  agrees : ∀ i, F (vertex i) = f i
  estimate : ∀ s : Finset I, s.card ≤ n → ∀ D : ℝ, 0 ≤ D →
    (∀ i ∈ s, ∀ j ∈ s, dist (f i) (f j) ≤ D) →
    ∀ u v, Face s u → Face s v → ∀ δ : ℝ, 0 ≤ δ → (∀ i, |u i - v i| ≤ δ) →
      dist (F u) (F v) ≤ C * D * δ

private theorem restrict_weights (hu : Face s u) (hv : Face t v) {δ : ℝ} (hδ : δ < 1)
    (h : ∀ i, |u i - v i| ≤ δ) :
    ∃ w, Face s w ∧ Face t w ∧ (∀ i, |u i - w i| ≤ δ) ∧ (∀ i, |w i - v i| ≤ δ) := by
  classical
  let w : I → ℝ := fun i => if i ∈ t then u i else 0
  have hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    by_cases hi : i ∈ t
    · simpa [w,hi] using hu.bound i
    · simp [w,hi]
  obtain ⟨j,hj⟩ := hu.peak
  have hjt : j ∈ t := by
    by_contra hjt
    have := h j
    rw [hj,hv.vanish j hjt,sub_zero,abs_one] at this
    linarith
  have hp : ∃ i, w i = 1 := ⟨j,by simp [w,hjt,hj]⟩
  refine ⟨w,⟨hw,hp,fun i hi => by simp [w,hu.vanish i hi]⟩,
    ⟨hw,hp,fun i hi => by simp [w,hi]⟩,?_,?_⟩
  · intro i
    by_cases hi : i ∈ t
    · simpa [w,hi] using (abs_nonneg _).trans (h i)
    · simpa [w,hi,hv.vanish i hi] using h i
  · intro i
    by_cases hi : i ∈ t
    · simpa [w,hi] using h i
    · simpa [w,hi,hv.vanish i hi] using (abs_nonneg _).trans (h i)

/-- Compare weights in distinct faces. For close weights their common face
contains a weight close to both. Otherwise compare through two vertices. -/
theorem Filling.cross {C D δ : ℝ} {f : I → Y} {F : (I → ℝ) → Y}
    (hF : Filling n C f F) (hs : s.card ≤ n) (ht : t.card ≤ n)
    (hu : Face s u) (hv : Face t v) (hD : 0 ≤ D)
    (hd : ∀ i, i ∈ s ∨ i ∈ t → ∀ j, j ∈ s ∨ j ∈ t → dist (f i) (f j) ≤ D)
    (hδ : 0 ≤ δ) (h : ∀ i, |u i - v i| ≤ δ) :
    dist (F u) (F v) ≤ 3 * C * D * δ := by
  have hu' := hF.estimate s hs D hD fun i hi j hj => hd i (.inl hi) j (.inl hj)
  have hv' := hF.estimate t ht D hD fun i hi j hj => hd i (.inr hi) j (.inr hj)
  have hc := hF.constant
  have hc' : 0 ≤ C := by linarith
  rcases lt_or_ge δ 1 with hlt | hge
  · obtain ⟨w,hws,hwt,hw,hw'⟩ := restrict_weights hu hv hlt h
    refine (dist_triangle _ (F w) _).trans ?_
    linarith only [hu' u w hu hws δ hδ hw, hv' w v hwt hv δ hδ hw',
      show 0 ≤ C * D * δ by positivity]
  · obtain ⟨i,hi⟩ := hu.peak
    obtain ⟨j,hj⟩ := hv.peak
    have his := hu.peak_mem hi
    have hjt := hv.peak_mem hj
    have ei := vertex_face his
    have ej := vertex_face hjt
    have hx := hu' _ _ hu ei 1 zero_le_one (hu.dist_le_one ei)
    have hy := hv' _ _ ej hv 1 zero_le_one (ej.dist_le_one hv)
    rw [hF.agrees] at hx hy
    have hm := hd i (.inl his) j (.inr hjt)
    linarith only [dist_triangle (F u) (f i) (F v),dist_triangle (f i) (f j) (F v),
      hx,hy,hm,mul_le_mul_of_nonneg_right hc hD,
      mul_le_mul_of_nonneg_left hge (mul_nonneg hc' hD)]



/-- The relative boundary of a face, where some weight vanishes. -/
@[expose] def Boundary (s : Finset I) (u : I → ℝ) : Prop := Face s u ∧ ∃ i ∈ s, u i = 0

theorem Boundary.restrict (hu : Boundary s u) (hs : s.card = n+1) :
    ∃ t : Finset I, t ⊆ s ∧ t.card ≤ n ∧ Face t u := by
  classical
  obtain ⟨h,i,hi,hu⟩ := hu
  refine ⟨s.erase i, Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hi,hs]; omega,
    h.bound,h.peak,?_⟩
  intro j hj
  by_cases hji : j = i
  · exact hji.symm ▸ hu
  · exact h.vanish j (fun hj' => hj (Finset.mem_erase.mpr ⟨hji,hj'⟩))

theorem Boundary.nonempty (hs : 1 < s.card) : ∃ u, Boundary s u := by
  classical
  obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp hs
  exact ⟨_,vertex_face hi,j,hj,by simp [vertex,hne.symm]⟩

/-- Cone coordinates of a normalized weight on a nonsingleton face. -/
theorem Face.direction (hu : Face s u) (hs : 1 < s.card) :
    ∃ (w : {v // Boundary s v}) (r : ℝ), 0 ≤ r ∧
      ∀ i ∈ s, u i = 1 - r + r * w.val i := by
  classical
  obtain ⟨k,hk,hmin⟩ := s.exists_min_image u (Finset.card_pos.mp (by omega))
  rcases (hu.bound k).2.eq_or_lt with h | h
  · obtain ⟨w,hw⟩ := Boundary.nonempty hs
    refine ⟨⟨w,hw⟩,0,le_rfl,fun i hi => ?_⟩
    have he : u i = 1 := le_antisymm (hu.bound i).2 (h ▸ hmin i hi)
    simp [he]
  · let w (i : I) := if i ∈ s then (u i - u k) / (1 - u k) else 0
    have hpos := sub_pos.mpr h
    have hb : ∀ i, w i ∈ Set.Icc (0:ℝ) 1 := by
      intro i
      by_cases hi : i ∈ s
      · have hw : w i = (u i - u k) / (1 - u k) := by simp [w,hi]
        rw [hw]
        exact ⟨div_nonneg (sub_nonneg.mpr (hmin i hi)) hpos.le,
          (div_le_one hpos).mpr (by linarith [(hu.bound i).2])⟩
      · simp [w,hi]
    obtain ⟨j,hj⟩ := hu.peak
    have hp : ∃ i, w i = 1 := ⟨j,by simp [w,hu.peak_mem hj,hj,hpos.ne']⟩
    have hw : Boundary s w :=
      ⟨⟨hb,hp,fun i hi => by simp [w,hi]⟩,k,hk,by simp [w]⟩
    refine ⟨⟨w,hw⟩,1-u k,hpos.le,fun i hi => ?_⟩
    change u i = 1 - (1-u k) + (1-u k) * w i
    rw [show w i = (u i - u k) / (1 - u k) by simp [w,hi],mul_div_cancel₀ _ hpos.ne']
    ring



theorem Boundary.direction_dist {w z : I → ℝ} (hw : Boundary s w) (hz : Boundary s z)
    {r t δ : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hu : ∀ i ∈ s, u i = 1 - r + r * w i) (hv : ∀ i ∈ s, v i = 1 - t + t * z i)
    (hδ : ∀ i, |u i - v i| ≤ δ) :
    |r-t| ≤ δ ∧ ∀ i ∈ s, r * |w i - z i| ≤ 2 * δ := by
  obtain ⟨i,hi,hwi⟩ := hw.2
  obtain ⟨j,hj,hzj⟩ := hz.2
  have h : |r-t| ≤ δ := by
    rw [abs_le]
    constructor
    · have h := hv j hj
      rw [hzj] at h
      linarith only [h,hu j hj,(abs_le.mp (hδ j)).2,mul_nonneg hr (hw.1.bound j).1]
    · have h := hu i hi
      rw [hwi] at h
      linarith only [h,hv i hi,(abs_le.mp (hδ i)).1,mul_nonneg ht (hz.1.bound i).1]
  refine ⟨h, fun k hk => ?_⟩
  have hl : |(r-t)*(1-z k)| ≤ δ := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hz.1.bound k).2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [(hz.1.bound k).1])).trans h
  rw [← abs_of_nonneg hr,← abs_mul,abs_le]
  constructor <;> linarith only [hu k hk,hv k hk,(abs_le.mp (hδ k)).1,
    (abs_le.mp (hδ k)).2,(abs_le.mp hl).1,(abs_le.mp hl).2]

theorem Boundary.direction_self {w : I → ℝ} (hu : Boundary s u) (hw : Boundary s w)
    {r : ℝ} (hr : 0 ≤ r) (he : ∀ i ∈ s, u i = 1 - r + r * w i) : w = u ∧ r = 1 := by
  have hi : ∀ i ∈ s, u i = 1 - 1 + 1 * u i := by simp
  have h := hw.direction_dist hu hr zero_le_one he hi (δ := 0) (by simp)
  have hr1 : r = 1 := sub_eq_zero.mp (abs_nonpos_iff.mp h.1)
  refine ⟨funext fun i => ?_,hr1⟩
  by_cases hmem : i ∈ s
  · simpa [hr1] using (he i hmem).symm
  · rw [hw.1.vanish i hmem,hu.1.vanish i hmem]

end LeanGeometry.QValued.Whitney
