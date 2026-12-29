module

public import LeanGeometry.Analysis.RescaledPotentialGrowthMatrix
public import LeanGeometry.Analysis.RescaledPotentialGrowthSaturation
import LeanGeometry.Analysis.RescaledPotentialGrowthRank
import LeanGeometry.Analysis.RescaledPotentialGrowthLaplace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Saturation of the determinant density from a tilted volume identity

First pass to the limiting matrix at fixed positive scale. Then choose
the maximal almost everywhere order of the determinant ratio. The Laplace
comparison and the variance inequality force the resulting normalized
ratio to tend to one almost everywhere.
-/

public section
namespace LeanGeometry
open Filter MeasureTheory Real Set Topology Matrix
open scoped ComplexOrder

variable {n : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X → ℝ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The tilted density identity passes to a pointwise limit of the
rescaled forms. The initial positive coefficient u stays fixed here. -/
theorem integral_tilted_density_limit {a u v : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hm : Measurable F) (hn : ∀ x, 0 ≤ F x)
    (hi : ∀ t : ℝ, 0 < t → Integrable (fun x ↦ exp (-t * F x)) μ)
    {W A : X → Mat} {B : ℝ → X → Mat} {S : ℝ → X → ℝ}
    (hB : ∀ x, Tendsto (fun s ↦ B s x) atTop (𝓝 (A x)))
    (hS : ∀ x, Tendsto (fun s ↦ S s x) atTop (𝓝 (G x)))
    (hvol : ∀ s : ℝ, 0 ≤ s →
      let c := u + v * exp (-2 * a * s)
      let ρ := fun x ↦ exp (-(u * F x + v * S s x)) *
        (u • W x + v • B s x).det.re / (W x).det.re
      Integrable ρ μ ∧ (∫ x, ρ x ∂μ) = c ^ n * (∫ x, exp (-c * F x) ∂μ) ∧
      ∀ x, 0 ≤ ρ x ∧ ρ x ≤ (u + v) ^ n * exp (-u * F x)) :
    let ρ := fun x ↦ exp (-(u * F x + v * G x)) *
      ((u • W x + v • A x).det.re / (W x).det.re)
    Integrable ρ μ ∧ (∫ x, ρ x ∂μ) = u ^ n * (∫ x, exp (-u * F x) ∂μ) := by
  intro ρ
  let c (s : ℝ) := u + v * exp (-2 * a * s)
  let D (s : ℝ) (x : X) := exp (-(u * F x + v * S s x)) *
    (u • W x + v • B s x).det.re / (W x).det.re
  let M (x : X) := (u + v) ^ n * exp (-u * F x)
  have hd (x : X) : Tendsto (fun s ↦ D s x) atTop (𝓝 (ρ x)) := by
    have h : Continuous (fun p : ℝ × Mat ↦ exp (-(u * F x + v * p.1)) *
        (u • W x + v • p.2).det.re / (W x).det.re) := by fun_prop
    unfold ρ
    rw [← mul_div_assoc]
    exact (h.tendsto _).comp ((hS x).prodMk_nhds (hB x))
  have hb (s : ℝ) (hs : 0 ≤ s) (x : X) : ‖D s x‖ ≤ M x := by
    obtain ⟨h₁,h₂⟩ := (hvol s hs).2.2 x
    rw [Real.norm_eq_abs, abs_of_nonneg h₁]
    exact h₂
  have hM : Integrable M μ := (hi u hu).const_mul _
  constructor
  · have hm' (k : ℕ) : AEStronglyMeasurable (D k) μ := (hvol k (Nat.cast_nonneg k)).1.1
    have hρ : AEStronglyMeasurable ρ μ := aestronglyMeasurable_of_tendsto_ae atTop hm'
      (ae_of_all _ fun x ↦ (hd x).comp tendsto_natCast_atTop_atTop)
    exact hM.mono' hρ (ae_of_all _ fun x ↦ le_of_tendsto (hd x).norm
      ((eventually_ge_atTop 0).mono fun s hs ↦ hb s hs x))
  have ht : Tendsto (fun s ↦ ∫ x, D s x ∂μ) atTop (𝓝 (∫ x, ρ x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence M
      ((eventually_ge_atTop 0).mono fun s hs ↦ (hvol s hs).1.1)
      ((eventually_ge_atTop 0).mono fun s hs ↦ ae_of_all _ (hb s hs)) hM (ae_of_all _ hd)
  have hc : Tendsto c atTop (𝓝 u) := by
    have h := tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (mul_pos zero_lt_two ha) tendsto_id)
    simpa only [c, Function.comp_def, id_eq, neg_mul, mul_zero, add_zero] using
      (h.const_mul v).const_add u
  have hz := (hasDerivAt_laplace_moment hm hn hi 0 hu).continuousAt
  simp only [pow_zero, one_mul] at hz
  refine tendsto_nhds_unique ht (((hc.pow n).mul (hz.tendsto.comp hc)).congr' ?_)
  exact (eventually_ge_atTop 0).mono fun s hs ↦ (hvol s hs).2.1.symm

private theorem tendsto_pencil_weight (f g : ℝ) :
    Tendsto (fun u : ℝ ↦ exp (-(u * f + (1 - u) * g))) (𝓝[>] 0) (𝓝 (exp (-g))) := by
  have hc : Continuous (fun u : ℝ ↦ exp (-(u * f + (1 - u) * g))) := by fun_prop
  simpa only [zero_mul, sub_zero, one_mul, zero_add] using
    (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

private theorem exists_tilted_order {W A : Mat} (hw : W.PosDef)
    (ha : A.PosSemidef) (hle : (W - A).PosSemidef) {f g : ℝ} (hgf : g ≤ f) :
    let D := fun u : ℝ ↦ (u • W + (1 - u) • A).det.re / W.det.re
    let ρ := fun u : ℝ ↦ exp (-(u * f + (1 - u) * g)) * D u
    ∃ r : ℕ, r ≤ n ∧ ∃ c : ℝ, 0 < c ∧
      (∀ u ∈ Ioc (0 : ℝ) 1, u ^ r * ρ u / u ^ n ∈ Icc 0 (exp (-g))) ∧
      Tendsto (fun u : ℝ ↦ u ^ r * ρ u / u ^ n) (𝓝[>] 0) (𝓝 c) := by
  intro D ρ
  obtain ⟨r,hr,c,hc,hb,ht,_⟩ := exists_det_ratio_order hw ha hle
  refine ⟨r,hr,_,mul_pos (exp_pos (-g)) hc.1,?_,?_⟩
  · intro u hu
    obtain ⟨hn,hle'⟩ := hb u hu
    have he : exp (-(u * f + (1 - u) * g)) ≤ exp (-g) := by
      rw [exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hgf hu.1.le]
    unfold ρ
    rw [mul_left_comm, mul_div_assoc]
    exact ⟨mul_nonneg (exp_pos _).le hn,
      (mul_le_of_le_one_right (exp_pos _).le hle').trans he⟩
  refine ((tendsto_pencil_weight f g).mul ht).congr ?_
  intro u
  unfold ρ D
  rw [mul_left_comm (u ^ r), mul_div_assoc (exp _)]

/-- In the fixed reference frame, the determinant ratio normalized at
one common order tends to one almost everywhere. The scalar conclusion
can subsequently be transported to every chart of a manifold. -/
theorem exists_ae_det_ratio_limit {W A : X → Mat} {c : ℝ}
    (hW : ∀ x, (W x).PosDef) (hA : ∀ x, (A x).PosSemidef)
    (hle : ∀ x, (W x - A x).PosSemidef) (hG : Measurable G)
    (hn : ∀ x, 0 ≤ G x) (hGF : ∀ x, G x ≤ F x)
    (hF : ∀ v : ℝ, 0 < v → Integrable (fun x ↦ exp (-v * F x)) μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ M, ∀ x, M ≤ F x + c → |G x / (F x + c) - 1| ≤ ε)
    (hvol : ∀ u ∈ Ioc (0 : ℝ) 1,
      let ρ := fun x ↦ exp (-(u * F x + (1 - u) * G x)) *
        ((u • W x + (1 - u) • A x).det.re / (W x).det.re)
      Integrable ρ μ ∧ (∫ x, ρ x ∂μ) = u ^ n * (∫ x, exp (-u * F x) ∂μ))
    (hvar : ∀ v : ℝ, 0 < v → v * ((∫ x, exp (-v * G x) ∂μ) *
        (∫ x, G x ^ 2 * exp (-v * G x) ∂μ) - (∫ x, G x * exp (-v * G x) ∂μ) ^ 2) ≤
        (∫ x, exp (-v * G x) ∂μ) * ∫ x, G x * exp (-v * G x) ∂μ) :
    ∃ d : ℕ, d ≤ n ∧ ∀ᵐ x ∂μ, Tendsto (fun u : ℝ ↦ u ^ d *
      ((u • W x + (1 - u) • A x).det.re / (W x).det.re) / u ^ n) (𝓝[>] 0) (𝓝 1) := by
  by_cases hμ : μ = 0
  · subst μ
    exact ⟨0,Nat.zero_le _,by simp⟩
  let D (u : ℝ) (x : X) := (u • W x + (1 - u) • A x).det.re / (W x).det.re
  let ρ (u : ℝ) (x : X) := exp (-(u * F x + (1 - u) * G x)) * D u x
  have hi : Integrable (fun x ↦ exp (-G x)) μ := by
    simpa only [neg_one_mul] using integrable_exp_neg_of_ratio hG hn hF h 1 one_pos
  obtain ⟨d,hd,L,hL,ht,hlim⟩ := exists_normalized_density_limit (D := ρ) (n := n) hμ hi
    (fun u hu ↦ (hvol u hu).1) (fun x ↦ exists_tilted_order (hW x) (hA x) (hle x) (hGF x))
  have hl : Tendsto (fun u : ℝ ↦ u ^ d * ∫ x, exp (-u * F x) ∂μ) (𝓝[>] 0) (𝓝 L) := by
    refine ht.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with u hu hu'
    have hu₀ : 0 < u := hu
    have he : (∫ x, ρ u x ∂μ) = u ^ n * ∫ x, exp (-u * F x) ∂μ := (hvol u ⟨hu,hu'.le⟩).2
    rw [he]
    field_simp
  obtain ⟨hgi,hgl⟩ := rescaled_potential_laplace hG hn hGF hF h hl
  have hsat := hlim (rescaled_potential_laplace_le hG hn hgi hL hgl hvar)
  refine ⟨d,hd,?_⟩
  filter_upwards [hsat] with x hx
  have he := hx.div (tendsto_pencil_weight (F x) (G x)) (exp_pos _).ne'
  rw [div_self (exp_pos _).ne'] at he
  refine he.congr ?_
  intro u
  change u ^ d * (exp _ * D u x) / u ^ n / exp _ = u ^ d * D u x / u ^ n
  rw [mul_left_comm, mul_div_assoc, mul_div_cancel_left₀ _ (exp_pos _).ne']

end LeanGeometry
