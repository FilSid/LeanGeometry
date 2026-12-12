module

public import LeanGeometry.GMT.QValued.DLSMorrey
import Mathlib.Analysis.Normed.Affine.AddTorsor
import TauCeti.Analysis.Sobolev.W1p.DirichletGrowth
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-! # Morrey's estimate with an interior margin

For the Hölder bound on a ball it suffices to control energy on small
balls centered there. The margin can be chosen independently of the radius
of the target ball. The estimate includes the endpoint exponent one.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace TauCeti
open scoped Topology ENNReal
attribute [local instance] matchingMetric

variable {m : ℕ} {U : Opens (Source m)} {c : Source m}

private theorem gradient_bound {α A : ℝ} (u : W1p volume U 2) (hA : 0 ≤ A)
    {y : Source m} {r : ℝ} (hr : 0 < r) (hs : ball y r ⊆ (U : Set (Source m)))
    (he' : (∫ x in ball y r, ‖W1p.gradient u x‖ ^ 2) ≤ A * r ^ ((m : ℝ)-2+2*α)) :
    (∫ x in ball y r, ‖W1p.gradient u x‖) ≤
      (Real.sqrt (volume.real (ball (0 : Source m) 1)) * Real.sqrt A) *
        r ^ ((Module.finrank ℝ (Source m) : ℝ) - 1 + α) := by
  let : IsFiniteMeasure (volume.restrict (ball y r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hL : MemLp (fun x : Source m => ‖W1p.gradient u x‖) (ENNReal.ofReal 2)
      (volume.restrict (ball y r)) := by
    rw [ENNReal.ofReal_ofNat]
    exact (Lp.memLp _).norm.mono_measure (Measure.restrict_mono_set _ hs)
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

private theorem dyadic_holder_local {δ ε α L : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L)
    {g : Source m → ℝ} (hl : ∀ x ∈ ball c δ,
      ∀ y ∈ ball c δ, dist x y ≤ ε → dist (g x) (g y) ≤ L * dist x y ^ α)
    (n : ℕ) {x y : Source m} (hx : x ∈ ball c δ) (hy : y ∈ ball c δ)
    (hd : dist x y ≤ 2^n * ε) : dist (g x) (g y) ≤ 2^n * L * dist x y ^ α := by
  induction n generalizing x y with
  | zero => simpa using hl x hx y hy (by simpa using hd)
  | succ n ih =>
    let z := midpoint ℝ x y
    have hz : z ∈ ball c δ := (convex_ball _ _).midpoint_mem hx hy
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

/-- Interior Morrey estimate uniform in the center, open domain, target
dimension and multiplicity. The growth estimate need only hold up to scale s. -/
theorem dls_local_morrey (m : ℕ) {α δ s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n Q : ℕ} {c : Source m} {U : Opens (Source m)}
      {f : Source m → Sym (Source n) Q} {b : Fin m → Source m → ℝ} {A : ℝ},
      IsSobolevBound U 2 f b → 0 ≤ A →
      (∀ x ∈ ball c δ, ball x s ⊆ (U : Set (Source m))) →
      (∀ x ∈ ball c δ, ∀ r, 0 < r → r ≤ s →
        (∫ z in ball x r, ∑ j, (b j z)^2) ≤ A * r ^ ((m : ℝ) - 2 + 2 * α)) →
      f =ᵐ[volume.restrict (ball c δ)] dlsEssentialRep f ∧
      ∀ x ∈ ball c δ, ∀ y ∈ ball c δ,
        matchingDist (dlsEssentialRep f x) (dlsEssentialRep f y) ≤
          C * Real.sqrt A * dist x y ^ α := by
  let ε := s / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2 * δ / ε) (by norm_num : (1:ℝ) < 2)
  let M := volume.real (ball (0 : Source m) 1)
  let L := 2 * 2 ^ α * ((2:ℝ)^m / (1 - 2 ^ (-α))) *
    ((2:ℝ) ^ (m+1) / M * Real.sqrt M)
  refine ⟨2^k * |L|,by positivity,?_⟩
  intro n Q c U f b A hb hA hsub hgrowth
  have hin : ball c δ ⊆ (U : Set (Source m)) := fun x hx => hsub x hx (mem_ball_self hs)
  let : ProperSpace (Sym (Source n) Q) := matching_properSpace
  let : Nonempty (Sym (Source n) Q) := ⟨f c⟩
  let T := denseSeq (Sym (Source n) Q)
  choose w hw hw' using fun i => hb.probe_energy (Ω:=U) (T i)
  let g := fun i => TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (w i))
  apply dls_holder_of_dense_probes isOpen_ball hα T (denseRange_denseSeq _) f g
  · intro i
    refine ae_restrict_of_ae_restrict_of_subset hin ((hw i).symm.trans ?_)
    rw [W1p.valueL_apply]
    exact W1p.ae_eq_preciseRepresentative (w i)
  intro i
  have hgrad (x : Source m) (hx : x ∈ ball c δ) (r : ℝ) (hr : 0 < r) (hr' : r ≤ s) :=
    gradient_bound (w i) hA hr ((ball_subset_ball hr').trans (hsub x hx))
      ((hw' i _ ((ball_subset_ball hr').trans (hsub x hx))).trans (hgrowth x hx r hr hr'))
  have hlo : ∀ x ∈ ball c δ, ∀ y ∈ ball c δ, dist x y ≤ ε →
      dist (g i x) (g i y) ≤ (|L| * Real.sqrt A) * dist x y ^ α := by
    intro x hx y hy hd
    have hx1 : 2 * dist x y < s := by dsimp [ε] at hd; linarith
    have hy1 : dist x y < s := by dsimp [ε] at hd; linarith
    have h := W1p.dist_preciseRepresentative_le_of_setIntegral_norm_gradient_le
      (M := Real.sqrt M * Real.sqrt A) hα (w i) (x := x) (y := y)
      ((closedBall_subset_ball hx1).trans (hsub x hx))
      (fun r hr hr' => hgrad x hx r hr (hr'.trans hx1.le))
      (fun r hr hr' => hgrad y hy r hr (hr'.trans hy1.le))
    have hf : Module.finrank ℝ (Source m) = m := by simp [Source]
    rw [hf] at h
    refine h.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self L) (Real.sqrt_nonneg A))
      (Real.rpow_nonneg dist_nonneg _)))
    dsimp [L,M]
    ring
  intro x hx y hy
  have hd : dist x y ≤ 2^k * ε :=
    ((dist_triangle x c y).trans_lt
      (add_lt_add (mem_ball.mp hx) (show dist c y < δ by rw [dist_comm]; exact mem_ball.mp hy))).le.trans
      (by rw [← two_mul]; exact ((div_lt_iff₀ hε).mp hk).le)
  rw [mul_assoc (2^k) |L|]
  exact dyadic_holder_local hα.le (by positivity) hlo k hx hy hd

end LeanGeometry.QValued
