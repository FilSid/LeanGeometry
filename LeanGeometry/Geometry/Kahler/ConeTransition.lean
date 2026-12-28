module

public import LeanGeometry.Geometry.Kahler.ConeSublevelCutoff
public import LeanGeometry.Geometry.Kahler.ConeDrift
import LeanGeometry.Geometry.Kahler.ConeLocalEnergy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise control of cutoff energy

The derivative of the smooth transition is nonnegative. Consequently
the term involving the energy of the logarithmic potential has the
correct sign in the divergence identity, with a factor of 1/(j+1).
On the inner sublevel the outer transition makes no contribution.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter Set Real
open scoped Manifold ContDiff Topology

private theorem transition_deriv_zero {t : ℝ} (ht : 1 < t) :
    deriv smoothTransition t = 0 := by
  have he : smoothTransition =ᶠ[𝓝 t] fun _ ↦ 1 :=
    (lt_mem_nhds ht).mono fun _ h ↦ smoothTransition.one_of_one_le h.le
  rw [he.deriv_eq, deriv_const]

private theorem transition_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, deriv smoothTransition t ∈ Icc (0 : ℝ) M := by
  have hs : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff (n := 1)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hs.continuous_deriv le_rfl).continuousOn
  have h₀ := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨M, h₀, fun t ↦ ⟨smoothTransition.monotone.deriv_nonneg, ?_⟩⟩
  rcases lt_or_ge t 0 with ht | ht
  · have he : smoothTransition =ᶠ[𝓝 t] fun _ ↦ 0 :=
      (gt_mem_nhds ht).mono fun _ h ↦ smoothTransition.zero_of_nonpos h.le
    rwa [he.deriv_eq, deriv_const]
  rcases le_or_gt t 1 with ht' | ht'
  · exact (le_abs_self _).trans (hM t ⟨ht, ht'⟩)
  · rwa [transition_deriv_zero ht']

private theorem transition_estimate {t p q L G R F C M m : ℝ}
    (hC : 0 ≤ C) (ht : t ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) M)
    (hq : q ∈ Icc (0 : ℝ) (M / m))
    (hL : 0 ≤ L) (hG : 0 ≤ G) (hR : |R| ≤ C) (hF : -C ≤ F)
    (hcs : R ^ 2 ≤ G * L) :
    let H := t * F + (-p * R + q * L)
    let D := (1 + M) * C
    let W := p ^ 2 * G - 2 * p * q * R + q ^ 2 * L
    0 ≤ H + D ∧ W ≤ 2 * M ^ 2 * G + 2 * M / m * (H + D) ∧
      (p = 0 → W ≤ M / m * (H + D)) := by
  intro H D W
  have ha : q * L ≤ H + D := by
    have h₁ := mul_le_mul_of_nonneg_left hF ht.1
    have h₂ := mul_le_of_le_one_left hC ht.2
    have h₃ := (mul_le_mul_of_nonneg_left ((le_abs_self R).trans hR) hp.1).trans
      (mul_le_mul_of_nonneg_right hp.2 hC)
    unfold H D
    linarith only [h₁, h₂, h₃]
  have hb : q ^ 2 * L ≤ M / m * (H + D) := by
    rw [sq, mul_assoc]
    exact mul_le_mul hq.2 ha (mul_nonneg hq.1 hL) (hq.1.trans hq.2)
  refine ⟨(mul_nonneg hq.1 hL).trans ha, ?_, ?_⟩
  · have hc : -(2 * p * q * R) ≤ p ^ 2 * G + q ^ 2 * L := by
      apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (sq_nonneg _) hG)
        (mul_nonneg (sq_nonneg _) hL))
      have hr := mul_le_mul_of_nonneg_left hcs (sq_nonneg (2 * p * q))
      nlinarith only [hr, sq_nonneg (p ^ 2 * G - q ^ 2 * L)]
    have hM := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.1 hp.2 2) hG
    rw [mul_div_assoc]
    unfold W
    linarith only [hc, hb, hM]
  · intro he
    simpa only [W, he, sq, zero_mul, mul_zero, sub_zero, zero_add] using hb

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem chain_pair (hw : IsPositiveForm w) (f r T : FunR) {g : ℝ → ℝ} {d : ℝ}
    (he : ∀ y, T y = g (f y)) (x : X) (h : HasDerivAt g d (f x)) :
    hw.gradientPair T r x = d * hw.gradientPair f r x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hg : HasDerivAt g d ((f ∘ e.val.symm) (e.val x)) := by
    rwa [Function.comp_apply, e.val.left_inv hx]
  have hd := hg.comp_hasFDerivAt (e.val x)
    ((smooth_in_chart f e hz).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (T ∘ e.val.symm) (e.val x) (hw.chartGradient r e (e.val x)) = _
  rw [show T ∘ e.val.symm = g ∘ (f ∘ e.val.symm) from funext fun _ ↦ he _, hd.fderiv]
  rfl

private theorem transition_pair (hw : IsPositiveForm w) (f ℓ : FunR) (b : ℝ) (j : ℕ)
    (x : X) (r : FunR) :
    let p := deriv smoothTransition (b + 2 - f x) * smoothTransition (1 + ℓ x / (j + 1 : ℝ))
    let q := smoothTransition (b + 2 - f x) * deriv smoothTransition (1 + ℓ x / (j + 1 : ℝ)) /
      (j + 1 : ℝ)
    hw.gradientPair (sublevelCutoff f ℓ b j) r x =
      -p * hw.gradientPair f r x + q * hw.gradientPair ℓ r x := by
  intro p q
  let m : ℝ := j + 1
  let g := fun t : ℝ ↦ smoothTransition (b + 2 - t)
  let h := fun t : ℝ ↦ smoothTransition (1 + t / m)
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff (n := ⊤)
  have hs' := fun t ↦ (hs.differentiable (by simp) t).hasDerivAt
  have hg : ContDiff ℝ ∞ g := hs.comp (contDiff_const.sub contDiff_id)
  have hh : ContDiff ℝ ∞ h := hs.comp (contDiff_const.add (contDiff_id.div_const m))
  let A : FunR := ⟨g ∘ f, hg.comp_contMDiff f.contMDiff⟩
  let B : FunR := ⟨h ∘ ℓ, hh.comp_contMDiff ℓ.contMDiff⟩
  have hdg : HasDerivAt g (-deriv smoothTransition (b + 2 - f x)) (f x) := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (hs' _).comp (f x) ((hasDerivAt_id' (f x)).const_sub (b + 2))
  have hdh : HasDerivAt h (deriv smoothTransition (1 + ℓ x / m) / m) (ℓ x) := by
    simpa only [Function.comp_def, ← mul_div_assoc, mul_one] using
      (hs' _).comp (ℓ x) (((hasDerivAt_id' (ℓ x)).div_const m).const_add 1)
  rw [show sublevelCutoff f ℓ b j = A * B from rfl, hw.gradientPair_mul_left,
    hw.chain_pair f r A (fun _ ↦ rfl) x hdg, hw.chain_pair ℓ r B (fun _ ↦ rfl) x hdh]
  change smoothTransition (b + 2 - f x) * _ + smoothTransition (1 + ℓ x / m) * _ = _
  unfold p q m
  ring

/-- The integrand of integration by parts against the logarithmic
potential controls the cutoff energy, with constants independent of the
cutoff index and the point. In the inner sublevel there is no term from
the gradient of the soliton potential. -/
theorem sublevelCutoff_bounds (hw : IsPositiveForm w) (f ℓ : FunR) (b : ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hdr : ∀ x, -C ≤ hw.driftLaplacian f ℓ x)
    (hp : ∀ x, |hw.gradientPair f ℓ x| ≤ C) :
    let T := sublevelCutoff f ℓ b
    let H := fun j x ↦ T j x * hw.driftLaplacian f ℓ x + hw.gradientPair (T j) ℓ x
    ∃ M D : ℝ, 0 ≤ M ∧ ∀ j x, 0 ≤ H j x + D ∧
      hw.gradientSq (T j) x ≤ 2 * M ^ 2 * hw.gradientSq f x +
        2 * M / (j + 1 : ℝ) * (H j x + D) ∧
      (f x ≤ b → hw.gradientSq (T j) x ≤ M / (j + 1 : ℝ) * (H j x + D)) := by
  intro T H
  obtain ⟨M,hM,hd⟩ := transition_deriv_bound
  refine ⟨M, (1 + M) * C, hM, fun j x ↦ ?_⟩
  let m : ℝ := j + 1
  let y := b + 2 - f x
  let z := 1 + ℓ x / m
  let p := deriv smoothTransition y * smoothTransition z
  let q := smoothTransition y * deriv smoothTransition z / m
  have hm : 0 ≤ m := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have ht : T j x ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (smoothTransition.nonneg y) (smoothTransition.nonneg z),
      (mul_le_of_le_one_right (smoothTransition.nonneg y) (smoothTransition.le_one z)).trans
        (smoothTransition.le_one y)⟩
  have h₁ : p ∈ Icc (0 : ℝ) M :=
    ⟨mul_nonneg (hd y).1 (smoothTransition.nonneg z),
      (mul_le_of_le_one_right (hd y).1 (smoothTransition.le_one z)).trans (hd y).2⟩
  have h₂ : q ∈ Icc (0 : ℝ) (M / m) :=
    ⟨div_nonneg (mul_nonneg (smoothTransition.nonneg y) (hd z).1) hm,
      div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left (hd z).1 (smoothTransition.le_one y)).trans (hd z).2) hm⟩
  have he (r : FunR) : hw.gradientPair (T j) r x =
      -p * hw.gradientPair f r x + q * hw.gradientPair ℓ r x :=
    hw.transition_pair f ℓ b j x r
  have hW : hw.gradientSq (T j) x =
      p ^ 2 * hw.gradientSq f x - 2 * p * q * hw.gradientPair f ℓ x + q ^ 2 * hw.gradientSq ℓ x := by
    rw [← hw.gradientPair_self, he, hw.gradientPair_comm f (T j), hw.gradientPair_comm ℓ (T j),
      he, he, hw.gradientPair_self, hw.gradientPair_self, hw.gradientPair_comm ℓ f]
    ring
  have h := transition_estimate hC ht h₁ h₂ (hw.gradientSq_nonneg ℓ x)
    (hw.gradientSq_nonneg f x) (hp x) (hdr x) (hw.gradientPair_sq_le f ℓ x)
  unfold H
  rw [he ℓ, hw.gradientPair_self, hW]
  refine ⟨h.1, h.2.1, fun hx ↦ h.2.2 ?_⟩
  have hy : 1 < y := by unfold y; linarith only [hx]
  unfold p
  rw [transition_deriv_zero hy, zero_mul]

end LeanGeometry.Kahler.IsPositiveForm
