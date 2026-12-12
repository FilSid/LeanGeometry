module

public import LeanGeometry.GMT.QValued.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import TauCeti.Analysis.Sobolev.W1p.DirichletGrowth
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-! # Scalar Dirichlet growth on the unit ball

De Lellis–Spadaro, Propositions 2.14 and 4.8. The proof of Proposition
2.14 uses a constant depending on the exponent as well as the dimension
and the interior radius. We pass from almost every radius at each
center to all admissible radii and apply the scalar growth theorem to the
precise representative. Midpoint subdivision handles distant points.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace TauCeti
open scoped Topology ENNReal

private theorem growth_mono_ae {R : ℝ} {g F : ℝ → ℝ} (hg : MonotoneOn g (Ioo 0 R))
    (hF : ContinuousOn F (Ioo 0 R)) (h : ∀ᵐ r ∂volume.restrict (Ioo 0 R), g r ≤ F r)
    {r : ℝ} (hr : r ∈ Ioo 0 R) : g r ≤ F r := by
  by_contra! hlt
  have hcont := hF.continuousAt (isOpen_Ioo.mem_nhds hr)
  have he : ∀ᶠ t in 𝓝[>] r, t ∈ Ioo 0 R ∧ F t < g r :=
    ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hr)).and
      (hcont.eventually (gt_mem_nhds hlt))).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hzero : volume (Ioo r u) = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at h
    refine measure_mono_null ?_ h
    intro t ht hle
    have ht' := hsub ht
    exact ht'.2.not_ge ((hg hr ht'.1 ht.1.le).trans (hle ht'.1))
  rw [Real.volume_Ioo] at hzero
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hu)).ne' hzero

variable {m : ℕ}
local notation "U" => (Opens.mk (ball (0 : Source m) 1) isOpen_ball)

private theorem inside_unit_ball {y : Source m} {r : ℝ} (hr : r < 1 - ‖y‖) :
    closedBall y r ⊆ ball 0 1 := by
  intro x hx
  rw [mem_ball]
  linarith [mem_closedBall.mp hx,dist_triangle x y 0,dist_zero_right y]

private theorem morrey_L1 {α A : ℝ} (u : W1p volume U 2) (hA : 0 ≤ A)
    {y : Source m} (he : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) (1-‖y‖)),
      (∫ x in ball y r, ‖W1p.gradient u x‖ ^ 2) ≤ A * r ^ ((m : ℝ)-2+2*α))
    {r : ℝ} (hr : 0 < r) (hr' : r < 1 - ‖y‖) :
    (∫ x in ball y r, ‖W1p.gradient u x‖) ≤
      (Real.sqrt (volume.real (ball (0 : Source m) 1)) * Real.sqrt A) *
        r ^ ((Module.finrank ℝ (Source m) : ℝ) - 1 + α) := by
  have hi : IntegrableOn (fun x => ‖W1p.gradient u x‖ ^ 2) (U : Set (Source m)) :=
    (MeasureTheory.Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq
  have hmono : MonotoneOn (fun t => ∫ x in ball y t, ‖W1p.gradient u x‖ ^ 2)
      (Ioo (0 : ℝ) (1-‖y‖)) := by
    intro a ha b hb hab
    exact setIntegral_mono_set
      (hi.mono_set (ball_subset_closedBall.trans (inside_unit_ball hb.2)))
      (.of_forall fun _ => sq_nonneg _) (.of_forall (ball_subset_ball hab))
  have hcont : ContinuousOn (fun t : ℝ => A * t ^ ((m : ℝ)-2+2*α)) (Ioo 0 (1-‖y‖)) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht => Or.inl ht.1.ne'))
  have he' := growth_mono_ae hmono hcont he (r := r) ⟨hr,hr'⟩
  let : IsFiniteMeasure (volume.restrict (ball y r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hL : MemLp (fun x : Source m => ‖W1p.gradient u x‖) (ENNReal.ofReal 2)
      (volume.restrict (ball y r)) := by
    rw [ENNReal.ofReal_ofNat]
    exact (Lp.memLp _).norm.mono_measure (Measure.restrict_mono_set _
      (ball_subset_closedBall.trans (inside_unit_ball hr')))
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _) (memLp_const 1) hL
  simp only [one_mul,one_pow,Real.rpow_two,setIntegral_const,smul_eq_mul,mul_one,
    ← Real.sqrt_eq_rpow] at hcs
  refine hcs.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he')
    (Real.sqrt_nonneg _)).trans (le_of_eq ?_))
  have hf : Module.finrank ℝ (Source m) = m := by simp [Source]
  rw [Measure.addHaar_real_ball_of_pos _ y hr,hf,Real.sqrt_mul (by positivity),
    Real.sqrt_mul hA,← Real.rpow_natCast,Real.sqrt_eq_rpow (r ^ (m : ℝ)),
    Real.sqrt_eq_rpow (r ^ ((m : ℝ)-2+2*α)),
    ← Real.rpow_mul hr.le,← Real.rpow_mul hr.le]
  rw [show (m : ℝ) - 1 + α = m * (1 / 2 : ℝ) + ((m : ℝ)-2+2*α)*(1/2) by ring,
    Real.rpow_add hr]
  ring

private theorem dyadic_holder_bound {δ ε α L : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L)
    {g : Source m → ℝ} (hl : ∀ x ∈ ball (0 : Source m) δ,
      ∀ y ∈ ball (0 : Source m) δ, dist x y ≤ ε → dist (g x) (g y) ≤ L * dist x y ^ α)
    (n : ℕ) {x y : Source m} (hx : x ∈ ball (0 : Source m) δ) (hy : y ∈ ball (0 : Source m) δ)
    (hd : dist x y ≤ 2^n * ε) : dist (g x) (g y) ≤ 2^n * L * dist x y ^ α := by
  induction n generalizing x y with
  | zero => simpa using hl x hx y hy (by simpa using hd)
  | succ n ih =>
    let z := midpoint ℝ x y
    have hz : z ∈ ball (0 : Source m) δ := (convex_ball _ _).midpoint_mem hx hy
    have hxz : dist x z = (2:ℝ)⁻¹ * dist x y := by
      simp [z,dist_left_midpoint]
    have hzy : dist z y = (2:ℝ)⁻¹ * dist x y := by
      simp [z,dist_midpoint_right]
    have hd' : (2:ℝ)⁻¹ * dist x y ≤ 2^n * ε := by rw [pow_succ] at hd; linarith
    have hp : ((2:ℝ)⁻¹ * dist x y) ^ α ≤ dist x y ^ α :=
      Real.rpow_le_rpow (by positivity) (by linarith [dist_nonneg (x := x) (y := y)]) hα
    have h₁ := ih hx hz (hxz.trans_le hd')
    have h₂ := ih hz hy (hzy.trans_le hd')
    rw [hxz] at h₁
    rw [hzy] at h₂
    have h₃ := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2^n * L by positivity)
    rw [pow_succ]
    linarith [dist_triangle (g x) (g z) (g y)]

/-- Morrey's estimate in the scalar case, with the original almost-everywhere
radius quantifier at every center. A single constant works for all Sobolev
functions and all energy upper bounds at the specified exponent and radius. -/
theorem dls_morrey_scalar (m : ℕ) {α δ : ℝ} (hα : 0 < α) (_hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : W1p volume
      (⟨ball (0 : Source m) 1,isOpen_ball⟩ : Opens (Source m)) 2) (A : ℝ), 0 ≤ A →
      (∀ y ∈ ball (0 : Source m) 1, ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) (1-‖y‖)),
        (∫ x in ball y r, ‖W1p.gradient u x‖ ^ 2) ≤ A * r ^ ((m : ℝ)-2+2*α)) →
      ∃ g : Source m → ℝ, (W1p.valueL u : Source m → ℝ) =ᵐ[volume.restrict
        (ball (0 : Source m) 1)] g ∧ ∀ x ∈ ball (0 : Source m) δ,
        ∀ y ∈ ball (0 : Source m) δ, dist (g x) (g y) ≤ C * Real.sqrt A * dist x y ^ α := by
  let ε := (1 - δ) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hδ1)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2 * δ / ε) (by norm_num : (1:ℝ) < 2)
  let M := volume.real (ball (0 : Source m) 1)
  let L := 2 * 2 ^ α * ((2:ℝ)^m / (1 - 2 ^ (-α))) *
    ((2:ℝ) ^ (m+1) / M * Real.sqrt M)
  refine ⟨2^n * |L|,by positivity,?_⟩
  intro u A hA he
  let g := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
  refine ⟨g,?_,?_⟩
  · rw [W1p.valueL_apply]
    exact W1p.ae_eq_preciseRepresentative u
  have hlo : ∀ x ∈ ball (0 : Source m) δ, ∀ y ∈ ball (0 : Source m) δ, dist x y ≤ ε →
      dist (g x) (g y) ≤ (|L| * Real.sqrt A) * dist x y ^ α := by
    intro x hx y hy hd
    have hx' : ‖x‖ < δ := by simpa only [mem_ball,dist_zero_right] using hx
    have hy' : ‖y‖ < δ := by simpa only [mem_ball,dist_zero_right] using hy
    have hx1 : 2 * dist x y < 1 - ‖x‖ := by dsimp [ε] at hd; linarith
    have hy1 : dist x y < 1 - ‖y‖ := by dsimp [ε] at hd; linarith
    have h := W1p.dist_preciseRepresentative_le_of_setIntegral_norm_gradient_le
      (M := Real.sqrt M * Real.sqrt A) hα u (x := x) (y := y) (inside_unit_ball hx1)
      (fun r hr hr' => morrey_L1 u hA (he x (ball_subset_ball hδ1.le hx)) hr
        (hr'.trans_lt hx1))
      (fun r hr hr' => morrey_L1 u hA (he y (ball_subset_ball hδ1.le hy)) hr
        (hr'.trans_lt hy1))
    have hf : Module.finrank ℝ (Source m) = m := by simp [Source]
    rw [hf] at h
    refine h.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self L) (Real.sqrt_nonneg A))
      (Real.rpow_nonneg dist_nonneg _)))
    dsimp [L,M]
    ring
  intro x hx y hy
  have hd : dist x y ≤ 2^n * ε :=
    ((dist_triangle x 0 y).trans_lt
      (add_lt_add (mem_ball.mp hx) (show dist 0 y < δ by rw [dist_comm]; exact mem_ball.mp hy))).le.trans
      (by rw [← two_mul]; exact ((div_lt_iff₀ hε).mp hn).le)
  rw [mul_assoc (2^n) |L|]
  exact dyadic_holder_bound hα.le (by positivity) hlo n hx hy hd

end LeanGeometry.QValued
