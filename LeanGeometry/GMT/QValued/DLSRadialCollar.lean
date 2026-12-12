module

public import LeanGeometry.GMT.QValued.DLSIntrinsicShell
import LeanGeometry.GMT.QValued.DLSIntrinsicAngular
import LeanGeometry.GMT.QValued.DLSVariationCompact
import LeanGeometry.GMT.QValued.DLSVariationLocal

/-!
# Intrinsic filling with a prescribed homogeneous collar

Use the intrinsic path from a Poincaré center to the angular data and
back to the center. The path is constant at the two ends of the shell
and agrees with the homogeneous extension for 3R/4 ≤ r ≤ (d+1)R.
It can therefore be pasted into a constant map on the surrounding ball.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology

variable {d : ℕ} {R : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "M" => ((d+1:ℕ):ℝ)
variable {x y : Source (d+1)}
attribute [local instance] matchingMetric
variable {n Q : ℕ} {G D : ℝ}
local notation "Z" => Sym (Source n) Q
local notation "B" => (3*M*R)
local notation "V" => dlsAnnulus x (R/4) B
local notation "𝒰" => Opens.mk (ball x B) isOpen_ball
local notation "μV" => volume.restrict (V : Set X)
local notation "E" => dlsIntrinsicEnergyCost Q

private theorem weight_bound {a r : ℝ} (ha : 0 < a) (hr : a < r) :
    (∫ t in Ioo a r, t^d * (t⁻¹)^2) ≤ r^(d+1) * (a⁻¹)^2 := by
  have hi : IntegrableOn (fun t : ℝ => t^d * (t⁻¹)^2) (Ioo a r) := by
    have h : ContinuousOn (fun t : ℝ => t^d * (t⁻¹)^2) (Icc a r) :=
      (continuous_pow d).continuousOn.mul
        ((continuousOn_id.inv₀ (fun t (ht : t ∈ Icc a r) => (ha.trans_le ht.1).ne')).pow _)
    exact (h.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hp := ha.trans hr
  calc
    _ ≤ ∫ _ in Ioo a r, r^d * (a⁻¹)^2 := by
      apply setIntegral_mono_on hi (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
      intro t ht
      have ht0 := ha.trans ht.1
      have hit : t⁻¹ ≤ a⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le ha ht.1.le
      exact mul_le_mul (pow_le_pow_left₀ ht0.le ht.2.le _)
        (pow_le_pow_left₀ (by positivity) hit _) (sq_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hr.le)]
      exact (mul_le_mul_of_nonneg_right (sub_le_self _ ha.le) (by positivity :
        0 ≤ r^d * (a⁻¹)^2)).trans_eq (by ring)

private theorem collar_mass {a r : ℝ} (ha : 0 < a) (hr : a < r)
    {f : S → Z} {T : Z}
    (hi : IntegrableOn (fun y => dist T (f (dlsDirection x y))^2)
      (dlsAnnulus x a r : Set X)) :
    (∫ y in (dlsAnnulus x a r : Set X), dist T (f (dlsDirection x y))^2) ≤
      r^(d+1) * ∫ θ : S, matchingDist (f θ) T ^ 2 ∂σ := by
  have h : IsDLSShell x a r (dlsAnnulus x a r) := IsDLSShell.annulus _ ha.le hr
  rw [h.integral_spheres hi]
  calc
    _ = (∫ t in Ioo a r, t^d) * ∫ θ : S, matchingDist (f θ) T ^ 2 ∂σ := by
      rw [← integral_mul_const]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      simp only [dls_direction_polar _ (ha.trans ht.1),Nat.add_sub_cancel,dist_comm T]
      rfl
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
      have hp := ha.trans hr
      have h' : (∫ t in Ioo a r, t^d) ≤ ∫ _ in Ioo a r, r^d := by
        apply setIntegral_mono_on ((continuous_pow d).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
        intro t ht
        exact pow_le_pow_left₀ (ha.trans ht.1).le ht.2.le d
      rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hr.le)] at h'
      exact h'.trans ((mul_le_mul_of_nonneg_right (sub_le_self _ ha.le)
        (by positivity : 0 ≤ r^d)).trans_eq (pow_succ' r d).symm)

private def time (x : X) (R : ℝ) (y : X) : ℝ :=
  min (4/R * (dist y x - R/2)) (4/R * (2*M*R - dist y x))

private theorem time_lip (x : X) (hR : 0 < R) :
    LipschitzWith ⟨4/R,by positivity⟩ (time x R) := by
  let L : ℝ≥0 := ⟨4/R,by positivity⟩
  have h : LipschitzWith L (fun y => 4/R * (dist y x - R/2)) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Real.dist_eq,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _) (by positivity)
  have h' : LipschitzWith L (fun y => 4/R * (2*M*R - dist y x)) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Real.dist_eq,← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_of_pos (by positivity),
      abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _) (by positivity)
  have hm := h.min h'
  rw [max_self] at hm
  exact hm

private theorem pasting [NeZero Q] (hR : 0 < R) {T : Z} {f : S → Z}
    (h : HasDirichletEnergy V
      (fun y => dlsIntrinsicPath (time x R y) T (f (dlsDirection x y))) D) :
    ∃ g : X → Z, HasDirichletEnergy 𝒰 g D ∧
      ∀ y, 3*R/4 ≤ dist y x → dist y x ≤ M*R → g y = f (dlsDirection x y) := by
  let K := closedBall x (2*M*R) \ ball x (R/2)
  have hk : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hp : R ≤ M*R := le_mul_of_one_le_left hR.le (by simp)
  have hs : K ⊆ (V : Set X) := by
    intro y hy
    have hl := not_lt.mp (mt mem_ball.mpr hy.2)
    have hu := mem_closedBall.mp hy.1
    exact ⟨mem_ball.mpr (by linarith),fun h' => by linarith [mem_closedBall.mp h']⟩
  have hc := dls_constant_energy (U:=V) (isBounded_ball.subset sdiff_subset) T
  have ht := SameSobolevTrace.of_eq_off_compact (Ω:=V) h.1 hc.1 hk hs (by
    filter_upwards with y hy
    apply dlsIntrinsicPath_start
    unfold time
    by_cases hm : y ∈ closedBall x (2*M*R)
    · have hm' : y ∈ ball x (R/2) := by_contra fun hn => hy ⟨hm,hn⟩
      exact min_le_of_left_le (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (mem_ball.mp hm').le))
    · exact min_le_of_right_le (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (not_le.mp (mt mem_closedBall.mpr hm)).le)))
  have hu : V ≤ 𝒰 := fun _ hy => hy.1
  have hg := (dls_constant_energy (U:=𝒰) isBounded_ball T).paste isBounded_ball hu hc h ht
  rw [sub_self,zero_add] at hg
  refine ⟨_,hg,fun y hl hr => ?_⟩
  have hy : y ∈ V :=
    ⟨mem_ball.mpr (by linarith),fun h' => by linarith [mem_closedBall.mp h']⟩
  rw [dlsPaste_of_mem hy]
  apply dlsIntrinsicPath_end
  rw [time,le_min_iff]
  constructor <;> rw [div_mul_eq_mul_div,le_div_iff₀ hR] <;> linarith


/-- A dimension-dependent multiple of the natural energy scale suffices
to fill any angular profile while preserving a homogeneous collar. -/
theorem dls_intrinsic_radial_collar (n Q : ℕ) [NeZero Q] (hd : 2 ≤ d+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : X) {R : ℝ}, 0 < R →
      ∀ {f : S → Sym (Source n) Q} {G : ℝ}, HasSphereDirichletEnergy 1 f G →
      ∃ (g : X → Sym (Source n) Q) (D : ℝ),
        HasDirichletEnergy (ball x (3*M*R)) g D ∧
        (∀ y, 3*R/4 ≤ dist y x → dist y x ≤ M*R → g y = f (dlsDirection x y)) ∧
        D ≤ C * R * (R^d / R^2 * G) := by
  obtain ⟨P,hP,hp⟩ := dls_intrinsic_angular_poincare Q n hd
  have he := dlsIntrinsicEnergyCost_pos Q
  refine ⟨dlsIntrinsicEnergyCost Q * (3*M)^(d+1) * 16 * (1 + M*P),by positivity,?_⟩
  intro z r hr f G hG
  obtain ⟨hf,b,hb,hg⟩ := hG
  simp only [one_pow,div_one,one_mul] at hg
  have h0 : 0 ≤ G := hg.symm ▸ integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨T,hT⟩ := hp _ _ hb.1
  rw [← hg] at hT
  have hm : r ≤ M*r := le_mul_of_one_le_left hr.le (by simp)
  have ha : 0 < r/4 := by positivity
  have hlt : r/4 < 3*M*r := by linarith
  let W := dlsAnnulus z (r/4) (3*M*r)
  have hw : IsDLSShell z (r/4) (3*M*r) W := IsDLSShell.annulus _ ha.le hlt
  have hw' : IsBounded (W : Set X) := isBounded_ball.subset sdiff_subset
  obtain ⟨F,hF,-⟩ := (hf.radial hd hw (Or.inr ha)).existsUnique_dirichletEnergy hw.isOpen hw'
  have hF' := hb.1.radial_energy hd hw (Or.inr ha) hF
  rw [← hg,Nat.add_sub_cancel] at hF'
  have hF'' := hF'.trans (mul_le_mul_of_nonneg_right (weight_bound ha hlt) h0)
  have hC := dls_constant_energy (U:=W) hw' T
  obtain ⟨D,hD,hle⟩ := dls_intrinsic_energy hw' hC hF (time_lip z hr)
  obtain ⟨g,hg',hc⟩ := pasting (T:=T) (f:=f) hr hD
  obtain ⟨_,hs⟩ := hC.1.2.2
  obtain ⟨_,ht⟩ := hF.1.2.2
  have hi := collar_mass (x:=z) (T:=T) (f:=f) ha hlt
    (hs.dist_scalar hw' one_le_two ht).1.integrable_sq
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hT (by positivity))
  refine ⟨g,D,hg',hc,hle.trans ?_⟩
  rw [zero_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add hF''
    (mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ M*(4/r)^2))) he.le).trans_eq ?_
  rw [mul_pow (3*M) r, pow_succ r]
  field_simp
  ring

end LeanGeometry.QValued
