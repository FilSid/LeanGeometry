module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitLine
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-! # Powers of orbit line transitions on a regular circle reduction

Fix a single positive exponent on the whole compact regular level before
choosing any charts. Tensoring by this power removes the ambiguity in
the phase from either lift of a common orbit. This gives scalar transition
functions and local squared norms on the open sets of the ordinary orbit
space. Holomorphicity is tested on the uniformizing charts.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter MulAction Set
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (t : ℝ)

local notation "L" => (hw.circleLevel u hgen t)
local notation "Q" => (orbitRel.Quotient Circle L)
local notation "E" => (Fin (n - 1) → ℂ)
local notation "K" => 𝓘(ℂ, E)

/-- The standard character raised to one positive power is trivial on
every stabilizer of the given compact regular level. -/
theorem exists_pow_eq_one_circleLevel [T2Space X]
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) u t)
    (hc : IsCompact {b | u b = t}) :
    ∃ N : ℕ, 0 < N ∧ ∀ (p : hw.circleLevel u hgen t) (g : Circle), g • p = p → g ^ N = 1 := by
  obtain ⟨M, hM⟩ := hw.exists_bound_stabilizer_circleLevel u hgen t hreg hc
  refine ⟨M.factorial, Nat.factorial_pos _, ?_⟩
  intro p g hg
  obtain ⟨hf, -, hle⟩ := hM p
  obtain ⟨k, hk⟩ := Nat.dvd_factorial Nat.card_pos hle
  let a : stabilizer Circle p := ⟨g, hg⟩
  change (a : Circle) ^ M.factorial = 1
  rw [← Subgroup.coe_pow, hk, pow_mul, pow_card_eq_one', one_pow]
  rfl

namespace CircleQuotientChart

variable {hw u hgen t} {x x' x'' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)
    (D : hw.CircleQuotientChart u hgen t x') (F : hw.CircleQuotientChart u hgen t x'')

-- Auxiliary choices are used only to define total functions. The projection
-- formulas below apply to every choice of lift and rotation on the overlap.
private noncomputable def liftOrbit (q : Q) : C.U :=
  letI : Nonempty C.U := ⟨⟨0, C.zero_mem_U⟩⟩
  Function.invFun ((C.U : Set E).domRestrict C.proj) q

private theorem proj_liftOrbit {q : Q} (hq : q ∈ C.V) :
    C.proj (C.liftOrbit q) = q := by
  rw [← C.image_proj] at hq
  obtain ⟨z, hz, he⟩ := hq
  let : Nonempty C.U := ⟨⟨0, C.zero_mem_U⟩⟩
  exact Function.invFun_eq (f := (C.U : Set E).domRestrict C.proj) (b := q) ⟨⟨z, hz⟩, he⟩

private noncomputable def orbitPhase (q : Q) : Circle :=
  Function.invFun (fun g : Circle ↦ g • C.σ (C.liftOrbit q)) (D.σ (D.liftOrbit q))

private theorem orbitPhase_smul {q : Q} (hc : q ∈ C.V) (hd : q ∈ D.V) :
    C.orbitPhase D q • C.σ (C.liftOrbit q) = D.σ (D.liftOrbit q) :=
  Function.invFun_eq (f := fun g : Circle ↦ g • C.σ (C.liftOrbit q))
    (orbitRel_apply.mp (Quotient.exact ((D.proj_liftOrbit hd).trans (C.proj_liftOrbit hc).symm)))

/-- Component multiplier from the first chart to the second for the
`N`th tensor power. Its prescribed domain is the overlap `C.V ∩ D.V`. -/
noncomputable def orbitLineTransition (N : ℕ) (q : Q) : ℂ :=
  ((C.orbitPhase D q : ℂ) *
    Real.exp (D.y (t, D.liftOrbit q) - C.y (t, C.liftOrbit q))) ^ N

/-- Squared norm on the ordinary chart of the `N`th tensor power of the frame. -/
noncomputable def orbitLinePowerMetric (N : ℕ) (q : Q) : ℝ :=
  C.orbitLineMetric (C.liftOrbit q) ^ N

theorem orbitLineTransition_ne_zero (N : ℕ) (q : Q) : C.orbitLineTransition D N q ≠ 0 :=
  pow_ne_zero _ (mul_ne_zero (Circle.coe_ne_zero _) (Complex.ofReal_ne_zero.mpr
    (Real.exp_pos _).ne'))

theorem orbitLinePowerMetric_pos (N : ℕ) (q : Q) : 0 < C.orbitLinePowerMetric N q :=
  pow_pos (C.orbitLineMetric_pos _) _

theorem orbitLinePowerMetric_proj (N : ℕ) {z : E} (hz : z ∈ C.U) :
    C.orbitLinePowerMetric N (C.proj z) = C.orbitLineMetric z ^ N := by
  have hq : C.proj z ∈ C.V := C.image_proj ▸ mem_image_of_mem _ hz
  obtain ⟨g, hg⟩ : C.σ (C.liftOrbit (C.proj z)) ∈ orbit Circle (C.σ z) :=
    orbitRel_apply.mp (Quotient.exact (C.proj_liftOrbit hq))
  obtain ⟨h, -, he⟩ := (C.smul_eq_iff z hz _ (C.liftOrbit _).property g).mp hg
  rw [orbitLinePowerMetric, ← he, (C.orbitLine_invariant hz h).1]

private theorem continuousAt_of_comp_proj {Y : Type*} [TopologicalSpace Y] {f : Q → Y}
    {z : E} (hz : z ∈ C.U) (hf : ContinuousAt (f ∘ C.proj) z) :
    ContinuousAt f (C.proj z) := by
  let a : (C.U : Set E) := ⟨z, hz⟩
  have he := C.isOpenMap_proj.map_nhds_eq (x := a)
    C.continuousOn_proj.domRestrict.continuousAt
  change Tendsto f (𝓝 (((C.U : Set E).domRestrict C.proj) a)) (𝓝 (f (C.proj z)))
  rw [← he, tendsto_map'_iff]
  exact hf.tendsto.comp (continuous_subtype_val.tendsto a)

theorem contDiffAt_orbitLinePowerMetric_proj (N : ℕ) {z : E} (hz : z ∈ C.U) :
    ContDiffAt ℝ ∞ (C.orbitLinePowerMetric N ∘ C.proj) z := by
  apply ((C.orbitLineMetric_contDiffAt hz).pow N).congr_of_eventuallyEq
  filter_upwards [C.isOpen_U.eventually_mem hz] with a ha
  exact C.orbitLinePowerMetric_proj N ha

theorem continuousOn_orbitLinePowerMetric (N : ℕ) :
    ContinuousOn (C.orbitLinePowerMetric N) C.V := by
  rw [← C.image_proj]
  rintro _ ⟨z, hz, rfl⟩
  exact (C.continuousAt_of_comp_proj hz
    (C.contDiffAt_orbitLinePowerMetric_proj N hz).continuousAt).continuousWithinAt

/-- The local squared norms on the ordinary orbit space glue by the
squared modulus of the transition function. -/
theorem orbitLinePowerMetric_transition (N : ℕ) (q : Q) :
    C.orbitLinePowerMetric N q =
      ‖C.orbitLineTransition D N q‖ ^ 2 * D.orbitLinePowerMetric N q := by
  rw [orbitLinePowerMetric, orbitLinePowerMetric, orbitLineTransition, norm_pow, norm_mul,
    Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow, orbitLineMetric, orbitLineMetric,
    sq, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private theorem orbitLineMultiplier_phase (g : Circle) (b : ℂ) :
    (((Circle.exp b.re)⁻¹ * g : Circle) : ℂ) * Real.exp b.im = orbitLineMultiplier g b := by
  rw [Circle.coe_mul, Circle.coe_inv, Circle.coe_exp, ← Complex.exp_neg,
    Complex.ofReal_exp, mul_comm _ (g : ℂ), mul_assoc, ← Complex.exp_add, orbitLineMultiplier]
  congr 2
  apply Complex.ext <;> simp

variable {N : ℕ} (hN : ∀ (p : hw.circleLevel u hgen t) (g : Circle), g • p = p → g ^ N = 1)

include hN

private theorem pow_eq_one_of_smul_σ {z v : E} {g : Circle} (hz : z ∈ C.U) (hv : v ∈ C.U)
    (hg : g • C.σ z = C.σ v) :
    g ^ N = 1 ∧ C.y (t, v) = C.y (t, z) := by
  obtain ⟨h, rfl, rfl⟩ := (C.smul_eq_iff z hz v hv g).mp hg
  refine ⟨hN x h.val ?_, C.invariant_height z hz h⟩
  change h.val ∈ stabilizer Circle x
  rw [SubMulAction.stabilizer_of_subMul]
  exact h.property

/-- Any two lifts and any rotation between their real sections give the
same powered multiplier on the orbit space, even at an exceptional orbit. -/
theorem orbitLineTransition_proj {z v : E} {g : Circle}
    (hz : z ∈ C.U) (hv : v ∈ D.U) (hg : g • C.σ z = D.σ v) :
    C.orbitLineTransition D N (C.proj z) =
      ((g : ℂ) * Real.exp (D.y (t, v) - C.y (t, z))) ^ N := by
  let q := C.proj z
  have he : D.proj v = q := Quotient.sound (orbitRel_apply.mpr ⟨g, hg⟩)
  have hc : q ∈ C.V := C.image_proj ▸ mem_image_of_mem _ hz
  have hd : q ∈ D.V := by
    rw [← he, ← D.image_proj]
    exact mem_image_of_mem _ hv
  obtain ⟨a, ha⟩ : C.σ (C.liftOrbit q) ∈ orbit Circle (C.σ z) :=
    orbitRel_apply.mp (Quotient.exact (C.proj_liftOrbit hc))
  change a • C.σ z = C.σ (C.liftOrbit q) at ha
  have hb : (C.orbitPhase D q * a * g⁻¹) • D.σ v = D.σ (D.liftOrbit q) := by
    rw [← hg, mul_smul, inv_smul_smul, mul_smul, ha, C.orbitPhase_smul D hc hd]
  obtain ⟨hA, hC⟩ := C.pow_eq_one_of_smul_σ hN hz (C.liftOrbit q).property ha
  obtain ⟨hB, hD⟩ := D.pow_eq_one_of_smul_σ hN hv (D.liftOrbit q).property hb
  rw [mul_pow, mul_pow, hA, mul_one, inv_pow, mul_inv_eq_one] at hB
  rw [orbitLineTransition, hC, hD, mul_pow, mul_pow, ← Circle.coe_pow, hB, Circle.coe_pow]

theorem orbitLineTransition_self {q : Q} (hq : q ∈ C.V) :
    C.orbitLineTransition C N q = 1 := by
  have hz := (C.liftOrbit q).property
  have he := C.orbitLineTransition_proj C hN hz hz (one_smul Circle _)
  rwa [C.proj_liftOrbit hq, sub_self, Real.exp_zero, Complex.ofReal_one,
    Circle.coe_one, one_mul, one_pow] at he

/-- The ordinary triple overlap law in the order of composition of
component maps, allowing the same chart to occur twice. -/
theorem orbitLineTransition_cocycle {q : Q} (hc : q ∈ C.V) (hd : q ∈ D.V) (hf : q ∈ F.V) :
    D.orbitLineTransition F N q * C.orbitLineTransition D N q = C.orbitLineTransition F N q := by
  have hg : (D.orbitPhase F q * C.orbitPhase D q) • C.σ (C.liftOrbit q) =
      F.σ (F.liftOrbit q) := by
    rw [mul_smul, C.orbitPhase_smul D hc hd, D.orbitPhase_smul F hd hf]
  have he := C.orbitLineTransition_proj F hN (C.liftOrbit q).property
    (F.liftOrbit q).property hg
  rw [C.proj_liftOrbit hc] at he
  rw [he, orbitLineTransition, orbitLineTransition, ← mul_pow, mul_mul_mul_comm,
    Circle.coe_mul, ← Complex.ofReal_mul, ← Real.exp_add]
  have hy : F.y (t, F.liftOrbit q) - D.y (t, D.liftOrbit q) +
      (D.y (t, D.liftOrbit q) - C.y (t, C.liftOrbit q)) =
      F.y (t, F.liftOrbit q) - C.y (t, C.liftOrbit q) := by ring
  rw [hy]

/-- On an actual change of section the phase correction is the real part
of the translation. The resulting multiplier agrees with the given
holomorphic multiplier raised to the fixed power. -/
theorem orbitLineTransition_eq_pow {z v : E} {g : Circle} {b : ℂ}
    (hz : z ∈ C.U) (hv : v ∈ D.U) (hy : D.y (t, v) = C.y (t, z) + b.im)
    (hg : g • C.σ z = Circle.exp b.re • D.σ v) :
    C.orbitLineTransition D N (C.proj z) = orbitLineMultiplier g b ^ N := by
  have hg' : ((Circle.exp b.re)⁻¹ * g) • C.σ z = D.σ v := by
    rw [mul_smul, hg, inv_smul_smul]
  rw [C.orbitLineTransition_proj D hN hz hv hg', hy, add_sub_cancel_left,
    orbitLineMultiplier_phase]

variable (hh : ∀ g : Circle,
  ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun b : X ↦ g • b))

include hh

/-- At each pair of lifts of a common orbit the transition on the orbit
space pulls back to the powered holomorphic multiplier of a change of
flow coordinates on a whole neighborhood. -/
theorem exists_orbitLineTransition_eq_pow {z v : E}
    (hz : z ∈ C.U) (hv : v ∈ D.U) (he : C.proj z = D.proj v) :
    ∃ (g : Circle) (A : E → E) (B : E → ℂ),
      g • C.σ z = D.σ v ∧ A z = v ∧ IsLocalDiffeomorphAt K K ω A z ∧ ContDiffAt ℂ ω B z ∧
      (∀ᶠ p in 𝓝 (C.y (t, z) • Complex.I, z),
        D.box.symm (g • C.F p) = (p.1 + B p.2, A p.2)) ∧
      ∀ᶠ a in 𝓝 z, a ∈ C.U ∧ A a ∈ D.U ∧ C.proj a = D.proj (A a) ∧
        C.orbitLineTransition D N (C.proj a) = orbitLineMultiplier g (B a) ^ N := by
  obtain ⟨g, A, B, _, hg, hA, -, ha, hb, -, htr, hl⟩ :=
    C.exists_equivariant_transition D hh hz hv he
  refine ⟨g, A, B, hg, hA, ha, hb, htr.mono fun _ h ↦ h.2.2.2, ?_⟩
  filter_upwards [hl] with a h
  obtain ⟨hc, hd, hy, hσ, hp, -⟩ := h
  exact ⟨hc, hd, hp, C.orbitLineTransition_eq_pow D hN hc hd hy hσ⟩

theorem contDiffAt_orbitLineTransition_proj {z : E} (hz : z ∈ C.U) (hd : C.proj z ∈ D.V) :
    ContDiffAt ℂ ω (C.orbitLineTransition D N ∘ C.proj) z := by
  rw [← D.image_proj] at hd
  obtain ⟨v, hv, he⟩ := hd
  obtain ⟨g, A, B, -, -, -, hb, -, h⟩ :=
    C.exists_orbitLineTransition_eq_pow D hN hh hz hv he.symm
  exact ((contDiffAt_orbitLineMultiplier g hb).pow N).congr_of_eventuallyEq
    (h.mono fun _ h ↦ h.2.2.2)

/-- Continuity on the ordinary overlap follows by openness of the first
chart projection, including where there is no continuous choice of lifts. -/
theorem continuousOn_orbitLineTransition :
    ContinuousOn (C.orbitLineTransition D N) (C.V ∩ D.V) := by
  rintro q ⟨hc, hd⟩
  rw [← C.image_proj] at hc
  obtain ⟨z, hz, rfl⟩ := hc
  exact (C.continuousAt_of_comp_proj hz
    (C.contDiffAt_orbitLineTransition_proj D hN hh hz hd).continuousAt).continuousWithinAt

end CircleQuotientChart
end LeanGeometry.Kahler.IsPositiveForm
