module

public import LeanGeometry.GMT.QValued.DLSPinch

/-! # Uniform Lipschitz estimates for the localized homotopy -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {n Q : ℕ} {s t r k : ℝ} {P : Source n}
  {T A W : Sym (Source n) Q} {F : Sym (Source n) Q → Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym (Source n) Q

/-- Parameter −1 gives F and parameter 1 gives the identity. -/
@[expose] def dlsPinch (T : Z) (P : Y) (F : Z → Z) (r t : ℝ) (A : Z) : Z :=
  dlsContract P (dlsPinchScale r (dist A T) t) (if t ≤ 0 then F A else A)

theorem dlsPinch_left (T : Z) (P : Y) (F : Z → Z) (r : ℝ) :
    dlsPinch T P F r (-1) = F := by
  funext A
  simp [dlsPinch,dlsPinchScale,dlsContract_one]

theorem dlsPinch_right (T : Z) (P : Y) (F : Z → Z) (r : ℝ) :
    dlsPinch T P F r 1 = id := by
  funext A
  simp [dlsPinch,dlsPinchScale,dlsContract_one]

private theorem target_bound (hr : 0 < r) (hk : 0 ≤ k)
    (hP : dist T (Sym.replicate Q P) ≤ k*r)
    (hF : LipschitzWith 1 F) (hf : F T = T)
    (t : ℝ) (A W : Z) (h : dist A T ≤ dist W T) :
    dist (dlsContract P (dlsPinchScale r (dist A T) t) (F A))
      (dlsContract P (dlsPinchScale r (dist W T) t) (F W)) ≤ (3+k)*dist A W := by
  let a := dlsPinchScale r (dist A T) t
  let b := dlsPinchScale r (dist W T) t
  have h' : dist (F A) (F W) ≤ dist A W := by simpa using hF.dist_le_mul A W
  have hb := (dlsContract_short (Q:=Q) P (dlsPinchScale_mem r (dist W T) t)).dist_le_mul (F A) (F W)
  rw [NNReal.coe_one,one_mul] at hb
  have step : |a-b| * dist (F A) (Sym.replicate Q P) ≤ (2+k)*dist A W := by
    rcases le_total (2*r) (dist A T) with hA|hA
    · unfold a b
      rw [dlsPinchScale_far hr hA,dlsPinchScale_far hr (hA.trans h),sub_self,abs_zero,zero_mul]
      positivity
    have h₁ : |a-b| ≤ dist A W / r :=
      (dlsPinchScale_radial hr _ _ _).trans (div_le_div_of_nonneg_right
        (by simpa only [Real.dist_eq] using dist_dist_dist_le_left A W T) hr.le)
    have h₂ : dist (F A) (Sym.replicate Q P) ≤ (2+k)*r := by
      have hAT : dist (F A) T ≤ dist A T := by simpa [hf] using hF.dist_le_mul A T
      exact (dist_triangle _ T _).trans ((add_le_add (hAT.trans hA) hP).trans_eq
        (add_mul _ _ _).symm)
    exact (mul_le_mul h₁ h₂ dist_nonneg (by positivity)).trans_eq (by field_simp)
  refine (dist_triangle _ (dlsContract P b (F A)) _).trans ?_
  exact (add_le_add ((dlsContract_speed P (F A) a b).trans step)
    (hb.trans h')).trans_eq (by ring)

theorem dlsPinch_lip (hr : 0 < r) (hk : 0 ≤ k)
    (hP : dist T (Sym.replicate Q P) ≤ k*r)
    (hF : LipschitzWith 1 F) (hf : F T = T) (t : ℝ) :
    LipschitzWith ⟨3+k,by positivity⟩ (dlsPinch T P F r t) := by
  apply LipschitzWith.of_dist_le_mul
  intro A W
  let G := if t ≤ 0 then F else id
  have hG : LipschitzWith 1 G := by unfold G; split <;> [exact hF; exact LipschitzWith.id]
  have hfix : G T = T := by unfold G; split <;> [exact hf; rfl]
  have he (U : Z) : dlsPinch T P F r t U =
      dlsContract P (dlsPinchScale r (dist U T) t) (G U) := by simp [dlsPinch,G,ite_apply]
  rw [he,he]
  rcases le_total (dist A T) (dist W T) with h|h
  · exact target_bound hr hk hP hG hfix t A W h
  rw [dist_comm,dist_comm A W]
  exact target_bound hr hk hP hG hfix t W A h

private theorem pinch_point (hr : 0 < r)
    (hfix : ∀ A, dist A T ≤ 2*r → F A = A) (A : Z) (P : Y)
    (t : ℝ) (ht : 0 ≤ t) :
    dlsPinch T P F r t A = dlsContract P (dlsPinchScale r (dist A T) t) A := by
  unfold dlsPinch
  split
  next h =>
    have he := le_antisymm h ht
    rcases le_total (dist A T) (2*r) with hA|hA
    · rw [hfix A hA]
    · rw [he,dlsPinchScale_far hr hA,abs_zero,min_eq_left zero_le_one,
        dlsContract_zero,dlsContract_zero]
  rfl

private theorem pinch_speed_aux (A : Z) (P : Y) (r : ℝ) (T : Z) (s t : ℝ)
    (W : Z) {L : ℝ} (h : dist W (Sym.replicate Q P) ≤ L) :
    dist (dlsContract P (dlsPinchScale r (dist A T) s) W)
      (dlsContract P (dlsPinchScale r (dist A T) t) W) ≤ L * |s-t| := by
  rw [mul_comm L]
  exact (dlsContract_speed ..).trans
    (mul_le_mul (dlsPinchScale_parameter ..) h dist_nonneg (abs_nonneg _))

theorem dlsPinch_speed (hr : 0 < r) (hk : 0 ≤ k)
    (hP : dist T (Sym.replicate Q P) ≤ k*r)
    (hF : LipschitzWith 1 F) (hfix : ∀ A, dist A T ≤ 2*r → F A = A)
    (A : Z) (s t : ℝ) :
    dist (dlsPinch T P F r s A) (dlsPinch T P F r t A) ≤
      (if dist A T ≤ r then 0 else (1+k)*dist A T) * |s-t| := by
  split
  next h =>
    have h₁ := hfix A (h.trans (by linarith))
    simp [dlsPinch,h₁,dlsPinchScale_near hr h,dlsContract_one]
  next h =>
    let L := (1+k)*dist A T
    have hT := hfix T (by rw [dist_self]; positivity)
    have h₁ : dist A (Sym.replicate Q P) ≤ L := by
      unfold L
      rw [add_mul,one_mul]
      exact (dist_triangle A T _).trans (add_le_add le_rfl
        (hP.trans (mul_le_mul_of_nonneg_left (le_of_not_ge h) hk)))
    have h₂ : dist (F A) (Sym.replicate Q P) ≤ L := by
      have hf : dist (F A) T ≤ dist A T := by simpa [hT] using hF.dist_le_mul A T
      unfold L
      rw [add_mul,one_mul]
      exact (dist_triangle _ T _).trans (add_le_add hf
        (hP.trans (mul_le_mul_of_nonneg_left (le_of_not_ge h) hk)))
    have hn (s t : ℝ) (hs : s ≤ 0) (ht : t ≤ 0) :
        dist (dlsPinch T P F r s A) (dlsPinch T P F r t A) ≤ L * |s-t| := by
      simp only [dlsPinch,ite_eq_left hs,ite_eq_left ht]
      exact pinch_speed_aux _ _ _ _ _ _ _ h₂
    have hp (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
        dist (dlsPinch T P F r s A) (dlsPinch T P F r t A) ≤ L * |s-t| := by
      rw [pinch_point hr hfix A P s hs,pinch_point hr hfix A P t ht]
      exact pinch_speed_aux _ _ _ _ _ _ _ h₁
    have hm (s t : ℝ) (hs : s ≤ 0) (ht : 0 ≤ t) :
        dist (dlsPinch T P F r s A) (dlsPinch T P F r t A) ≤ L * |s-t| := by
      refine (dist_triangle _ (dlsPinch T P F r 0 A) _).trans
        ((add_le_add (hn s 0 hs le_rfl) (hp 0 t le_rfl ht)).trans_eq ?_)
      rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg ht,abs_of_nonpos hs,
        abs_of_nonpos (sub_nonpos.mpr (hs.trans ht))]
      ring
    rcases le_total s 0 with hs|hs <;> rcases le_total t 0 with ht|ht
    · exact hn s t hs ht
    · exact hm s t hs ht
    · rw [dist_comm,abs_sub_comm]
      exact hm t s ht hs
    · exact hp s t hs ht

end LeanGeometry.QValued
