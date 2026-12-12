module

public import LeanGeometry.GMT.QValued.DLSCircleMonodromy

/-! # Covering the angular circle by consecutive sectors

In the coordinate θ in [0, 2π], the Q preimages of exp(iθ) under
ζ ↦ ζ^Q have angles (θ + 2πj) / Q. This module constructs a single
parametrization from cyclic sheets, and a gluing principle for estimates
on adjacent sectors.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Topology
open scoped ENNReal
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))

variable {E : Type*} [NormedAddCommGroup E] {Q : ℕ} {p : ℝ≥0∞}

/-- Angle of the j-th branch of the Q-th root on the cut circle. -/
@[expose] def dlsRootAngle (i : Fin Q) (t : ℝ) : ℝ := (t + 𝓛 * i.val) / Q

private def edge (Q k : ℕ) : ℝ := 𝓛 * k / Q

private theorem edge_zero : edge Q 0 = 0 := by simp [edge]

private theorem edge_last (hQ : 0 < Q) : edge Q Q = 𝓛 := by
  exact mul_div_cancel_right₀ _ (by positivity)

private theorem edge_mono {i j : ℕ} (h : i ≤ j) : edge Q i ≤ edge Q j :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity)) (by positivity)

private theorem angle_zero (i : Fin Q) : dlsRootAngle i 0 = edge Q i.val := by
  simp [dlsRootAngle,edge]

private theorem angle_end (i : Fin Q) : dlsRootAngle i 𝓛 = edge Q (i.val+1) := by
  unfold dlsRootAngle edge
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm]

theorem dlsRootAngle_strictMono (i : Fin Q) : StrictMono (dlsRootAngle i) := by
  have hQ : 0 < Q := Nat.zero_lt_of_lt i.isLt
  exact fun _ _ h => div_lt_div_of_pos_right (add_lt_add_left h _) (by positivity)

theorem dlsRootAngle_mem (i : Fin Q) {t : ℝ} (ht : t ∈ 𝓘) : dlsRootAngle i t ∈ 𝓘 := by
  have hh := (dlsRootAngle_strictMono i).monotone
  constructor
  · refine le_trans ?_ (hh ht.1)
    rw [angle_zero,← edge_zero (Q := Q)]
    exact edge_mono (Nat.zero_le _)
  · refine le_trans (hh ht.2) ?_
    rw [angle_end,← edge_last (Nat.zero_lt_of_lt i.isLt)]
    exact edge_mono i.isLt

private theorem sector_angle (i : Fin Q) (x : ℝ)
    (hx : x ∈ Icc (edge Q i.val) (edge Q (i.val + 1))) :
    ∃ t ∈ 𝓘, dlsRootAngle i t = x := by
  have hQ : 0 < Q := Nat.zero_lt_of_lt i.isLt
  have hQ' : 0 < (Q:ℝ) := by positivity
  rw [← angle_zero i,← angle_end i] at hx
  have ha := (div_le_iff₀ hQ').mp hx.1
  have hb := (le_div_iff₀ hQ').mp hx.2
  refine ⟨x*Q - 𝓛*i.val,⟨?_,?_⟩,?_⟩
  · exact sub_nonneg.mpr (by simpa using ha)
  · exact sub_le_iff_le_add.mpr hb
  · unfold dlsRootAngle
    rw [sub_add_cancel,mul_div_cancel_right₀ _ hQ'.ne']

theorem exists_dlsRootAngle (hQ : 0 < Q) {x : ℝ} (hx : x ∈ 𝓘) :
    ∃ i : Fin Q, ∃ t ∈ 𝓘, dlsRootAngle i t = x := by
  have aux (k : ℕ) (hk : k < Q) (hle : x ≤ edge Q (k+1)) :
      ∃ i : Fin Q, ∃ t ∈ 𝓘, dlsRootAngle i t = x := by
    induction k with
    | zero =>
      exact ⟨⟨0,hk⟩,sector_angle ⟨0,hk⟩ x ⟨by simpa only [edge_zero] using hx.1,hle⟩⟩
    | succ k ih =>
      rcases le_total x (edge Q (k+1)) with h | h
      · exact ih (by omega) h
      · exact ⟨⟨k+1,hk⟩,sector_angle ⟨k+1,hk⟩ x ⟨h,hle⟩⟩
  exact aux (Q-1) (by omega) (by rw [Nat.sub_add_cancel hQ,edge_last hQ]; exact hx.2)

omit [NormedAddCommGroup E] in
private theorem sector_glue {u : ℝ → Fin Q → E} (hc : IsCyclicSelection u)
    {x y : ℝ} (hx : x ∈ 𝓘) (hy : y ∈ 𝓘) {i j : Fin Q}
    (h : dlsRootAngle i x = dlsRootAngle j y) : u x i = u y j := by
  wlog hij : i.val ≤ j.val generalizing i j x y
  · exact (this hy hx h.symm (le_of_not_ge hij)).symm
  rcases hij.eq_or_lt with he | hlt
  · obtain rfl := Fin.ext he
    rw [(dlsRootAngle_strictMono _).injective h]
  have hL : 0 < 𝓛 := by positivity
  have h' := (div_left_inj₀ (show (Q:ℝ) ≠ 0 by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne')).mp h
  have hgap : 𝓛 * (i.val + 1 : ℝ) ≤ 𝓛 * j.val :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hlt : (i.val:ℝ) + 1 ≤ j.val) hL.le
  rw [mul_add,mul_one] at hgap
  have heq : x = 𝓛 := by linarith [hy.1,hx.2]
  have hy0 : y = 0 := by linarith [hy.1,hx.2]
  obtain rfl := heq
  obtain rfl := hy0
  apply hc _ _ ∘ Or.inl
  have hs : 𝓛 * ((i.val:ℝ) + 1) = 𝓛 * j.val := by rw [mul_add,mul_one]; linarith
  exact_mod_cast (mul_left_cancel₀ hL.ne' hs)

/-- A cyclic family descends to one loop. Off the cut interval we use
the zero extension to count actual parametrizations without redundancy. -/
theorem IsCyclicSelection.descend (hQ : 0 < Q) {u : ℝ → Fin Q → E}
    (hc : IsCyclicSelection u) :
    ∃ h : ℝ → E, h 𝓛 = h 0 ∧ (∀ x ∉ 𝓘, h x = 0) ∧
      ∀ i t, t ∈ 𝓘 → h (dlsRootAngle i t) = u t i := by
  classical
  choose i t ht he using fun x : 𝓘 => exists_dlsRootAngle hQ x.prop
  let h (x : ℝ) := if hx : x ∈ 𝓘 then u (t ⟨x,hx⟩) (i ⟨x,hx⟩) else 0
  have hh (j : Fin Q) (s : ℝ) (hs : s ∈ 𝓘) : h (dlsRootAngle j s) = u s j := by
    rw [show h (dlsRootAngle j s) = _ from dite_eq_left (dlsRootAngle_mem j hs)]
    exact sector_glue hc (ht _) hs (he _)
  refine ⟨h,?_,fun x hx => dite_eq_right hx,hh⟩
  let a : Fin Q := ⟨0,hQ⟩
  let b : Fin Q := ⟨Q-1,by omega⟩
  have hL : 0 ≤ 𝓛 := by positivity
  have ha := hh a 0 (left_mem_Icc.mpr hL)
  have hb := hh b 𝓛 (right_mem_Icc.mpr hL)
  have he' : b.val + 1 = Q := Nat.sub_add_cancel hQ
  rw [angle_zero a, show a.val = 0 from rfl,edge_zero] at ha
  rw [angle_end b,he',edge_last hQ] at hb
  exact hb.trans ((hc b a (.inr ⟨he',rfl⟩)).trans ha.symm)

omit [NormedAddCommGroup E] in
/-- Closing a single-valued parametrization implies the cyclic endpoint condition. -/
theorem isCyclicSelection_root {h : ℝ → E} (he : h 𝓛 = h 0) :
    IsCyclicSelection (fun t (i : Fin Q) => h (dlsRootAngle i t)) := by
  intro i j hi
  dsimp only
  rw [angle_end,angle_zero]
  rcases hi with h | ⟨h,hj⟩
  · rw [h]
  · rw [h,hj,edge_last (Nat.zero_lt_of_lt i.isLt),edge_zero,he]


/-- A common additive control on the Q successive sectors gives an additive
control on the whole parametrization, including at the sector boundaries. -/
theorem dls_glue_sectors (hQ : 0 < Q) (h : ℝ → E) (W : ℝ → ℝ)
    (hc : ∀ (i : Fin Q), ∀ s ∈ 𝓘, ∀ t ∈ 𝓘, s ≤ t →
      dist (h (dlsRootAngle i s)) (h (dlsRootAngle i t)) ≤ W (dlsRootAngle i t) - W (dlsRootAngle i s)) :
    ∀ x ∈ 𝓘, ∀ y ∈ 𝓘, x ≤ y → dist (h x) (h y) ≤ W y - W x := by
  have sector (k) (hk : k < Q) (x y : ℝ) (hx : edge Q k ≤ x) (hy : y ≤ edge Q (k+1))
      (hxy : x ≤ y) : dist (h x) (h y) ≤ W y - W x := by
    let j : Fin Q := ⟨k,hk⟩
    obtain ⟨s,hs,rfl⟩ := sector_angle j x ⟨hx,hxy.trans hy⟩
    obtain ⟨t,ht,rfl⟩ := sector_angle j y ⟨hx.trans hxy,hy⟩
    exact hc j s hs t ht ((dlsRootAngle_strictMono j).le_iff_le.mp hxy)
  have aux (k : ℕ) (hk : k ≤ Q) (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ edge Q k)
      (hxy : x ≤ y) : dist (h x) (h y) ≤ W y - W x := by
    induction k generalizing x y with
    | zero =>
      rw [edge_zero] at hy
      rw [hxy.antisymm (hy.trans hx),dist_self,sub_self]
    | succ k ih =>
      rcases le_total y (edge Q k) with h₁ | h₁
      · exact ih (by omega) x y hx h₁ hxy
      rcases le_total (edge Q k) x with h₂ | h₂
      · exact sector k hk x y h₂ hy hxy
      refine (dist_triangle _ (h (edge Q k)) _).trans ?_
      exact (add_le_add (ih (by omega) x _ hx le_rfl h₂)
        (sector k hk _ y le_rfl hy h₁)).trans_eq (by ring)
  exact fun x hx y hy => aux Q le_rfl x y hx.1 (by rw [edge_last hQ]; exact hy.2)

end LeanGeometry.QValued
