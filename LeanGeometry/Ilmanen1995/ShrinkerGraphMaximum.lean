module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Strong comparison of two classical self-shrinker graphs

A local analytic step for Ilmanen (1995), Theorem 2. For graphs over a
common orthonormal coordinate plane through the pole at time `-1`, the
matrix of the principal part after clearing denominators is the identity
plus the tensor square of the gradient rotated by a right angle. We use a
strict exponential barrier and compare the equations at an interior
minimum. The graph representations and their classical equations must
still be supplied by the geometric regularity argument. -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology Metric

local notation "P" => ℝ × ℝ
local notation "e₁" => ((1, 0) : P)
local notation "e₂" => ((0, 1) : P)
local notation "D₁" => fderiv ℝ

noncomputable section

/-- Nondivergence graph equation at time `-1`, with the two coordinates
and the height taken in an orthonormal frame at the origin. -/
@[expose] public def IsClassicalShrinkerGraphOn (u : P → ℝ) (Ω : Set P) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω,
    let q : P := (-(D₁ u x e₂), D₁ u x e₁)
    D₁ (D₁ u) x e₁ e₁ + D₁ (D₁ u) x e₂ e₂ + D₁ (D₁ u) x q q +
      (1 + (q.1 ^ 2 + q.2 ^ 2)) * (u x - D₁ u x x) / 2 = 0

namespace ShrinkerGraphComparison

private def dot (a b : P) := a.1 * b.1 + a.2 * b.2

private def sq (a : P) := a.1 ^ 2 + a.2 ^ 2

private def rot (a : P) : P := (-a.2, a.1)

private def turn (u : P → ℝ) (x : P) : P := (-(D₁ u x e₂), D₁ u x e₁)

private def ray (x v : P) (s : ℝ) := x + s • v

private theorem ray_deriv (x v : P) (s : ℝ) : HasDerivAt (ray x v) v s := by
  unfold ray
  simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x

private theorem ray_zero (x v : P) : ray x v 0 = x := by simp [ray]

private theorem ray_tendsto (x v : P) : Tendsto (ray x v) (𝓝 0) (𝓝 x) := by
  simpa only [ray_zero] using (ray_deriv x v 0).continuousAt.tendsto

private theorem ray_differentials {u : P → ℝ} {x : P} (hu : ContDiffAt ℝ 2 u x) (v : P) :
    HasDerivAt (u ∘ ray x v) (D₁ u x v) 0 ∧
    HasDerivAt (deriv (u ∘ ray x v)) (D₁ (D₁ u) x v v) 0 := by
  have hu' : DifferentiableAt ℝ u (ray x v 0) := by
    rw [ray_zero]
    exact hu.differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (D₁ u) (ray x v 0) := by
    rw [ray_zero]
    exact (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : deriv (u ∘ ray x v) =ᶠ[𝓝 0] fun s ↦ D₁ u (ray x v s) v := by
    filter_upwards [(ray_tendsto x v).eventually (hu.eventually (by simp))] with s hs
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      (ray_deriv x v s)).deriv
  constructor
  · simpa only [ray_zero] using hu'.hasFDerivAt.comp_hasDerivAt 0 (ray_deriv x v 0)
  · apply HasDerivAt.congr_of_eventuallyEq _ heq
    simpa only [comp_apply, ray_zero, map_zero, add_zero] using
      (hd.hasFDerivAt.comp_hasDerivAt 0 (ray_deriv x v 0)).clm_apply (hasDerivAt_const (0 : ℝ) v)

private def barrier (y : P) (k a : ℝ) (x : P) := a * Real.exp (-k * sq (x-y))

private theorem barrier_ray_deriv (x y v : P) (k a s : ℝ) :
    HasDerivAt (barrier y k a ∘ ray x v)
      (-2*k*barrier y k a (ray x v s)*dot (ray x v s - y) v) s := by
  have h₁ : HasDerivAt (fun t : ℝ ↦ x.1 + t * v.1 - y.1) v.1 s := by
    simpa using (((hasDerivAt_id' s).mul_const v.1).const_add x.1).sub_const y.1
  have h₂ : HasDerivAt (fun t : ℝ ↦ x.2 + t * v.2 - y.2) v.2 s := by
    simpa using (((hasDerivAt_id' s).mul_const v.2).const_add x.2).sub_const y.2
  convert ((((h₁.pow 2).add (h₂.pow 2)).const_mul (-k)).exp.const_mul a) using 1
  · rfl
  · simp only [barrier, ray, dot, sq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,Pi.add_apply,Pi.pow_apply]
    ring

private theorem barrier_ray_second (x y v : P) (k a : ℝ) :
    HasDerivAt (deriv (barrier y k a ∘ ray x v))
      (2*k*barrier y k a x*(2*k*(dot (x-y) v)^2-sq v)) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ ↦ x.1 + t * v.1 - y.1) v.1 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const v.1).const_add x.1).sub_const y.1
  have h₂ : HasDerivAt (fun t : ℝ ↦ x.2 + t * v.2 - y.2) v.2 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const v.2).const_add x.2).sub_const y.2
  have hd : HasDerivAt (fun s ↦ dot (ray x v s - y) v) (sq v) 0 := by
    convert ((h₁.mul_const v.1).add (h₂.mul_const v.2)) using 1
    · rfl
    · simp [sq, pow_two]
  have hD := ((barrier_ray_deriv x y v k a 0).const_mul (-2*k)).mul hd
  rw [show deriv (barrier y k a ∘ ray x v) =
    fun s ↦ -2*k*barrier y k a (ray x v s)*dot (ray x v s-y) v from
      funext fun s ↦ (barrier_ray_deriv x y v k a s).deriv]
  convert hD using 1
  · rfl
  · simp only [comp_apply, ray_zero]
    ring

private theorem second_nonneg {g : ℝ → ℝ} {r : ℝ} (hm : IsLocalMin g 0)
    (hc : ContinuousAt g 0) (h : HasDerivAt (deriv g) r 0) : 0 ≤ r := by
  by_contra! hn
  have hmax := isLocalMax_of_deriv_deriv_neg (show deriv (deriv g) 0 < 0 by rwa [h.deriv])
    hm.deriv_eq_zero hc
  have heq : g =ᶠ[𝓝 0] fun _ ↦ g 0 := by
    filter_upwards [hm,hmax] with t h₁ h₂
    exact le_antisymm h₂ h₁
  have hh := h.deriv
  rw [heq.deriv.deriv_eq] at hh
  simp at hh
  exact hn.ne hh.symm

private theorem contact_derivatives {u v : P → ℝ} {x y : P} {k a : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hm : IsLocalMin (fun z ↦ u z - v z - barrier y k a z) x) (w : P) :
    let c := 2*k*barrier y k a x
    D₁ v x w = D₁ u x w + c*dot (x-y) w ∧
    c*(2*k*(dot (x-y) w)^2 - sq w) ≤ D₁ (D₁ u) x w w - D₁ (D₁ v) x w w := by
  let g (s : ℝ) := u (ray x w s) - v (ray x w s) - barrier y k a (ray x w s)
  have hm' : IsLocalMin g 0 := by
    filter_upwards [(ray_tendsto x w).eventually hm] with s hs
    simpa only [g,ray_zero] using hs
  obtain ⟨hu₁,hu₂⟩ := ray_differentials hu w
  obtain ⟨hv₁,hv₂⟩ := ray_differentials hv w
  have hFirst := (hu₁.sub hv₁).sub (barrier_ray_deriv x y w k a 0)
  have hDiff : deriv g =ᶠ[𝓝 0] (deriv (u ∘ ray x w) - deriv (v ∘ ray x w) -
      deriv (barrier y k a ∘ ray x w)) := by
    filter_upwards [(ray_tendsto x w).eventually (hu.eventually (by simp)),
      (ray_tendsto x w).eventually (hv.eventually (by simp))] with s hus hvs
    have hU := (hus.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (ray_deriv x w s)
    have hV := (hvs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (ray_deriv x w s)
    have hB := barrier_ray_deriv x y w k a s
    simp only [Pi.sub_apply,hU.deriv,hV.deriv,hB.deriv]
    exact ((hU.sub hV).sub hB).deriv
  constructor
  · have hz : D₁ u x w - D₁ v x w - -2*k*barrier y k a (ray x w 0)*dot (ray x w 0-y) w = 0 :=
      hFirst.deriv.symm.trans hm'.deriv_eq_zero
    rw [ray_zero] at hz
    linarith only [hz]
  · have hSecond := ((hu₂.sub hv₂).sub (barrier_ray_second x y w k a)).congr_of_eventuallyEq hDiff
    exact sub_nonneg.mp (second_nonneg hm' hFirst.continuousAt hSecond)

private def coeff (u v : P → ℝ) (y x : P) :=
  let p := turn u x
  let q := turn v x
  let d := rot (x-y)
  let A := D₁ (D₁ v) x
  2 + sq p + (A d q + A p d) +
    ((dot d q + dot p d)*(v x - D₁ v x x) - (1 + sq p)*dot (x-y) x)/2

variable {Ω : Set P} {u v : P → ℝ}

private theorem continuousOn_coeff (ho : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω) (y : P) :
    ContinuousOn (coeff u v y) Ω := by
  have hd := hv.continuousOn_fderiv_of_isOpen ho (by norm_num)
  have hH := (hv.fderiv_of_isOpen ho (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen ho le_rfl
  have hturn (f : P → ℝ) (hf : ContDiffOn ℝ 2 f Ω) : ContinuousOn (turn f) Ω := by
    have h := hf.continuousOn_fderiv_of_isOpen ho (by norm_num)
    exact (h.clm_apply continuousOn_const).neg.prodMk (h.clm_apply continuousOn_const)
  have hp := hturn u hu
  have hq := hturn v hv
  have hr : ContinuousOn (fun x ↦ rot (x-y)) Ω :=
    ((continuousOn_id.sub continuousOn_const).snd.neg).prodMk
      (continuousOn_id.sub continuousOn_const).fst
  have hdot {f g : P → P} (h : ContinuousOn f Ω) (h' : ContinuousOn g Ω) :
      ContinuousOn (fun x ↦ dot (f x) (g x)) Ω :=
    (h.fst.mul h'.fst).add (h.snd.mul h'.snd)
  have hs : ContinuousOn (fun x ↦ sq (turn u x)) Ω := (hp.fst.pow 2).add (hp.snd.pow 2)
  exact ((continuousOn_const.add hs).add
    (((hH.clm_apply hr).clm_apply hq).add ((hH.clm_apply hp).clm_apply hr))).add
    (((((hdot hr hq).add (hdot hp hr)).mul (hv.continuousOn.sub (hd.clm_apply continuousOn_id))).sub
      ((continuousOn_const.add hs).mul (hdot (continuousOn_id.sub continuousOn_const) continuousOn_id))).div_const 2)

private theorem sq_nonnegative (x : P) : 0 ≤ sq x := add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem variation_sq {p q d : P} {c : ℝ} (he : q = p + c • d) :
    sq q = sq p + c*(dot d q + dot p d) := by
  rw [he]
  simp only [sq,dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

private theorem variation_hessian (A : P →L[ℝ] P →L[ℝ] ℝ)
    {p q d : P} {c : ℝ} (he : q = p + c • d) :
    A q q = A p p + c*(A d q + A p d) := by
  rw [he]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  ring

private theorem compare_arithmetic {U V A B du dv u₀ v₀ e h s t c d : ℝ}
    (ho : v₀ ≤ u₀) (hs : 0 ≤ s) (hc : 0 < c)
    (hU : U + (1 + s)*(u₀ - du)/2 = 0)
    (hV : V + (B+c*h) + (1 + (s+c*t))*(v₀ - (du+c*d))/2 = 0)
    (hLB : c*(e-2-s) ≤ U - (V+B)) (hv : dv = du+c*d) (ha : A = v₀-dv) :
    e ≤ 2 + s + h + (t*A - (1+s)*d)/2 := by
  rw [ha, hv]
  have hnn := mul_nonneg (add_nonneg zero_le_one hs) (sub_nonneg.mpr ho)
  apply le_of_mul_le_mul_left _ hc
  linarith only [hnn,hU,hV,hLB]

set_option maxHeartbeats 550000 in
private theorem compare_at_min {x y : P} {k a : ℝ} (ho : IsOpen Ω)
    (hu : IsClassicalShrinkerGraphOn u Ω) (hv : IsClassicalShrinkerGraphOn v Ω)
    (hx : x ∈ Ω) (hord : v x ≤ u x) (hk : 0 < k) (ha : 0 < a)
    (hm : IsLocalMin (fun z ↦ u z - v z - barrier y k a z) x) :
    2*k*sq (x-y) ≤ coeff u v y x := by
  let c := 2*k*barrier y k a x
  let p := turn u x
  let q := turn v x
  let d := rot (x-y)
  let A := D₁ (D₁ v) x
  let B := D₁ (D₁ u) x
  have hc : 0 < c := by dsimp [c,barrier]; positivity
  have hDer := contact_derivatives (hu.1.contDiffAt (ho.mem_nhds hx))
    (hv.1.contDiffAt (ho.mem_nhds hx)) hm
  have hq : q = p + c • d := by
    have h₁ := (hDer e₁).1
    have h₂ := (hDer e₂).1
    change D₁ v x e₁ = _ + c * _ at h₁
    change D₁ v x e₂ = _ + c * _ at h₂
    ext <;> simp [p,q,turn,h₁,h₂,d,rot,dot] ; ring
  have hu' : (B e₁ e₁ + B e₂ e₂ + B p p) + (1+sq p)*(u x - D₁ u x x)/2 = 0 :=
    hu.2 x hx
  have hv' : (A e₁ e₁ + A e₂ e₂ + A q q) + (1+sq q)*(v x - D₁ v x x)/2 = 0 :=
    hv.2 x hx
  rw [variation_hessian A hq, variation_sq hq, (hDer x).1] at hv'
  have hLB : c*(2*k*sq (x-y) - 2 - sq p) ≤
      (B e₁ e₁ + B e₂ e₂ + B p p) - (A e₁ e₁ + A e₂ e₂ + A p p) := by
    have h₁ := (hDer e₁).2
    have h₂ := (hDer e₂).2
    have h₃ := (hDer p).2
    have hPos := mul_nonneg (mul_nonneg hc.le (show 0 ≤ 2*k by positivity))
      (sq_nonneg (dot (x-y) p))
    change c*(2*k*(dot (x-y) p)^2-sq p) ≤ B p p - A p p at h₃
    have hDot : (dot (x-y) e₁)^2 + (dot (x-y) e₂)^2 = sq (x-y) := by simp [sq,dot]
    rw [← hDot]
    rw [show sq e₁ = 1 by norm_num [sq]] at h₁
    rw [show sq e₂ = 1 by norm_num [sq]] at h₂
    dsimp only [c,A,B] at *
    linarith only [h₁,h₂,h₃,hPos]
  exact compare_arithmetic hord (sq_nonnegative p) hc hu' hv' hLB (hDer x).1 rfl

/-- The topology on the coordinate product uses the maximum norm, whereas
the exponential barrier uses the Euclidean squared length. -/
private theorem compare_norm_sq (x : P) : ‖x‖ ^ 2 ≤ sq x ∧ sq x ≤ 2 * ‖x‖ ^ 2 := by
  have h₁ : x.1 ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le x) 2
  have h₂ : x.2 ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le x) 2
  unfold sq
  refine ⟨?_, by linarith only [h₁,h₂]⟩
  rw [Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- A point at least as close as the contact point to the center of the
barrier is strictly inside the ball where we minimize. -/
private theorem interior_of_sq_le {x y z : P} {r : ℝ} (hr : 0 < r)
    (hy : y ∈ ball z (r/4)) (hx : sq (x-y) ≤ sq (z-y)) : x ∈ ball z r := by
  have hzy : ‖z-y‖ < r/4 := by rw [← dist_eq_norm,dist_comm]; exact hy
  have hxy : ‖x-y‖ ^ 2 ≤ 2 * ‖z-y‖ ^ 2 :=
    (compare_norm_sq (x-y)).1.trans (hx.trans (compare_norm_sq (z-y)).2)
  have hd : dist x y < r/2 := by
    rw [dist_eq_norm]
    have h1 := pow_lt_pow_left₀ hzy (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    by_contra! h
    nlinarith only [h1,hxy,pow_le_pow_left₀ (show 0 ≤ r/2 by positivity) h 2, sq_nonneg r]
  exact (dist_triangle x y z).trans_lt (by linarith only [hd,mem_ball.mp hy,hr])

private theorem exists_strict_coefficient (ho : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    {z : P} {r : ℝ} (hr : 0 < r) (hK : closedBall z r ⊆ Ω)
    (y : P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℝ, 0 < k ∧ ∀ x ∈ closedBall z r, δ ≤ dist x y → coeff u v y x < 2*k*sq (x-y) := by
  obtain ⟨p,hp,hmax⟩ := (isCompact_closedBall z r).exists_isMaxOn
    ⟨z,mem_closedBall_self hr.le⟩ ((continuousOn_coeff ho hu hv y).mono hK)
  let C := coeff u v y p
  let k := (|C|+1) / δ^2
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨k,hk,?_⟩
  intro x hx hxy
  have hs : δ^2 ≤ sq (x-y) := by
    rw [dist_eq_norm] at hxy
    exact (pow_le_pow_left₀ hδ.le hxy 2).trans (compare_norm_sq (x-y)).1
  have hmul : k * δ^2 = |C|+1 := div_mul_cancel₀ _ (pow_ne_zero 2 hδ.ne')
  have hc : coeff u v y x ≤ C := hmax hx
  linarith only [hc,le_abs_self C,abs_nonneg C,hmul,mul_le_mul_of_nonneg_left hs hk.le]

/-- If the gap were positive at any sufficiently nearby point, centering
a barrier there would force a minimum away from both the center and the
boundary of the compact ball. At that minimum the two graph equations
contradict the choice of exponent. -/
private theorem contact_eventually (ho : IsOpen Ω)
    (hu : IsClassicalShrinkerGraphOn u Ω) (hv : IsClassicalShrinkerGraphOn v Ω)
    (hord : ∀ x ∈ Ω, v x ≤ u x) {z : P} (hz : z ∈ Ω) (he : u z = v z) :
    ∀ᶠ x in 𝓝 z, u x = v x := by
  obtain ⟨r,hr,hK⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  filter_upwards [ball_mem_nhds z (show 0 < r/4 by positivity)] with y hy
  have hyΩ : y ∈ Ω := hK (mem_closedBall.mpr ((mem_ball.mp hy).le.trans (by linarith)))
  by_contra hne
  have hpos : v y < u y := lt_of_le_of_ne (hord _ hyΩ) (Ne.symm hne)
  let a := (u y - v y)/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hnear : ∀ᶠ w in 𝓝 y, a < u w - v w :=
    ((hu.1.continuousOn.sub hv.1.continuousOn y hyΩ).continuousAt
      (ho.mem_nhds hyΩ)).eventually
        (eventually_gt_nhds (show a < u y - v y by dsimp [a]; linarith))
  obtain ⟨δ,hδ,hsmall⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨k,hk,hStrict⟩ := exists_strict_coefficient ho hu.1 hv.1 hr hK y hδ
  let g (x : P) := u x - v x - barrier y k a x
  have hb : Continuous (barrier y k a) := by unfold barrier sq; fun_prop
  have hg : ContinuousOn g (closedBall z r) :=
    ((hu.1.continuousOn.sub hv.1.continuousOn).sub hb.continuousOn).mono hK
  have hzK : z ∈ closedBall z r := mem_closedBall_self hr.le
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall z r).exists_isMinOn ⟨z,hzK⟩ hg
  have hm : u x - v x - barrier y k a x ≤ u z - v z - barrier y k a z := hmin hzK
  have hxΩ := hK hx
  have hbx : barrier y k a z ≤ barrier y k a x := by linarith only [hm,he,hord x hxΩ]
  have hxSq : sq (x-y) ≤ sq (z-y) := by
    unfold barrier at hbx
    have hh := Real.exp_le_exp.mp (le_of_mul_le_mul_left hbx ha)
    exact le_of_mul_le_mul_left (by linarith only [hh] : k*sq (x-y) ≤ k*sq (z-y)) hk
  have hxδ : δ ≤ dist x y := by
    by_contra! hlt
    have hsmallx : a < u x - v x := hsmall hlt
    have hle : barrier y k a x ≤ a := by
      exact mul_le_of_le_one_right ha.le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (sq_nonnegative _)))
    have hh : 0 < barrier y k a z := by dsimp [barrier]; positivity
    linarith only [hm,he,hh,hle,hsmallx]
  have hxInt := interior_of_sq_le hr hy hxSq
  have hl : IsLocalMin g x := hmin.isLocalMin
    (mem_of_superset (isOpen_ball.mem_nhds hxInt) ball_subset_closedBall)
  exact (hStrict x hx hxδ).not_ge (compare_at_min ho hu hv hxΩ (hord x hxΩ) hk ha hl)


private theorem rotated_hessian_identity (A : P →L[ℝ] P →L[ℝ] ℝ) (a b : ℝ) :
    A (a,b) (a,b) + A (-b,a) (-b,a) =
      (a^2+b^2) * (A e₁ e₁ + A e₂ e₂) := by
  have h (s t : ℝ) : ((s,t) : P) = s • e₁ + t • e₂ := by ext <;> simp
  rw [h a b,h (-b) a]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem graph_operator_zero_iff (A : P →L[ℝ] P →L[ℝ] ℝ) (a b h : ℝ) :
    A e₁ e₁ + A e₂ e₂ + A (-b,a) (-b,a) + (1+((-b)^2+a^2)) * h/2 = 0 ↔
    A e₁ e₁ + A e₂ e₂ - A (a,b) (a,b) / (1+(a^2+b^2)) + h/2 = 0 := by
  have hW : 0 < 1+(a^2+b^2) := by positivity
  conv_rhs => rw [← mul_eq_zero_iff_left hW.ne']
  have hm : A (a,b) (a,b) / (1+(a^2+b^2)) * (1+(a^2+b^2)) = A (a,b) (a,b) :=
    div_mul_cancel₀ _ hW.ne'
  constructor <;> intro he <;> linarith only [he,hm,rotated_hessian_identity A a b]

end ShrinkerGraphComparison

/-- The rotated-gradient equation is exactly the Laplacian minus the
rank-one Hessian correction from the inverse induced metric, with the
time `-1` shrinker term. No restriction on the slope is required. -/
public theorem isClassicalShrinkerGraphOn_iff {Ω : Set P} {u : P → ℝ} :
    IsClassicalShrinkerGraphOn u Ω ↔ ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω,
      let p : P := (D₁ u x e₁, D₁ u x e₂)
      D₁ (D₁ u) x e₁ e₁ + D₁ (D₁ u) x e₂ e₂ -
        D₁ (D₁ u) x p p / (1 + (p.1 ^ 2 + p.2 ^ 2)) +
        (u x - D₁ u x x) / 2 = 0 := by
  apply and_congr_right'
  exact forall_congr' fun x ↦ forall_congr' fun _ ↦
    ShrinkerGraphComparison.graph_operator_zero_iff (D₁ (D₁ u) x)
      (D₁ u x e₁) (D₁ u x e₂) (u x - D₁ u x x)

/-- Strong comparison at time `-1`. Two ordered classical self-shrinker
graphs that touch at one point of a connected open domain coincide
throughout the domain. -/
public theorem eqOn_of_ordered_classicalShrinkerGraphs {Ω : Set P} {u v : P → ℝ}
    (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hu : IsClassicalShrinkerGraphOn u Ω) (hv : IsClassicalShrinkerGraphOn v Ω)
    (hord : ∀ x ∈ Ω, v x ≤ u x) {z : P} (hz : z ∈ Ω) (he : u z = v z) : EqOn u v Ω := by
  let A := {x | x ∈ Ω ∧ u x = v x}
  let B := {x | x ∈ Ω ∧ v x < u x}
  have hA : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [ho.mem_nhds hx.1,
      ShrinkerGraphComparison.contact_eventually ho hu hv hord hx.1 hx.2] with y hy hy'
    exact ⟨hy,hy'⟩
  have hB : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hu' := (hu.1.continuousOn x hx.1).continuousAt (ho.mem_nhds hx.1)
    have hv' := (hv.1.continuousOn x hx.1).continuousAt (ho.mem_nhds hx.1)
    filter_upwards [ho.mem_nhds hx.1,
      (hu'.sub hv').eventually (eventually_gt_nhds (sub_pos.mpr hx.2))] with y hy hy'
    exact ⟨hy,sub_pos.mp hy'⟩
  have hd : Disjoint A B := disjoint_left.mpr fun _ hA hB ↦ hB.2.ne hA.2.symm
  have hsub : Ω ⊆ A ∪ B := by
    intro x hx
    rcases (hord x hx).eq_or_lt with h|h
    · exact Or.inl ⟨hx,h.symm⟩
    · exact Or.inr ⟨hx,h⟩
  rcases hc.subset_or_subset hA hB hd hsub with h | h
  · exact fun _ hx ↦ (h hx).2
  · exact False.elim ((h hz).2.ne he.symm)

end

end LeanGeometry.Ilmanen1995
