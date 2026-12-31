module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitLineBundle
import Mathlib.Util.AssertNoSorry

open KAWA Filter MulAction Bundle LeanGeometry.Kahler
open LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
open scoped ContDiff Manifold Topology ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (t : ℝ)
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun b : X ↦ g • b))

local notation "L" => (hw.circleLevel u hgen t)
local notation "Q" => (orbitRel.Quotient Circle L)
local notation "Idx" => (Σ x : L, hw.CircleQuotientChart u hgen t x)

section

variable {N : ℕ} (hN : ∀ (p : hw.circleLevel u hgen t) (g : Circle), g • p = p → g ^ N = 1)
    (hcharts : ∀ x : hw.circleLevel u hgen t, Nonempty (hw.CircleQuotientChart u hgen t x))

local notation "Z" => (hw.orbitLineBundleCore u hgen t hh hN hcharts)
local notation "H" => (hw.orbitLineHermitian u hgen t hh hN hcharts)

example : VectorBundle ℂ ℂ (Z).Fiber := inferInstance

example (q : Q) : Module.finrank ℂ ((Z).Fiber q) = 1 :=
  hw.finrank_orbitLineBundleCore_fiber u hgen t hh hN hcharts q

example (i : Idx) : ((Z).localTriv i).baseSet = i.2.V :=
  hw.orbitLineBundleCore_baseSet u hgen t hh hN hcharts i

example (i j : Idx) {q : Q} (hq : q ∈ i.2.V ∩ j.2.V) (a : ℂ) :
    ((Z).localTriv i).coordChangeL ℂ ((Z).localTriv j) q a =
      i.2.orbitLineTransition j.2 N q * a :=
  hw.orbitLineBundleCore_coordChangeL u hgen t hh hN hcharts i j hq a

-- The coordinate change in the actual bundle atlas along a flow box transition.
local notation "E" => (Fin (n - 1) → ℂ)
local notation "K" => 𝓘(ℂ, E)

example (i j : Idx) {z v : E} (hz : z ∈ i.2.U) (hv : v ∈ j.2.U) (he : i.2.proj z = j.2.proj v) :
    ∃ (g : Circle) (A : E → E) (B : E → ℂ),
      g • i.2.σ z = j.2.σ v ∧ A z = v ∧ IsLocalDiffeomorphAt K K ω A z ∧ ContDiffAt ℂ ω B z ∧
      (∀ᶠ p in 𝓝 (i.2.y (t, z) • Complex.I, z),
        j.2.box.symm (g • i.2.F p) = (p.1 + B p.2, A p.2)) ∧
      ∀ᶠ a in 𝓝 z, i.2.proj a = j.2.proj (A a) ∧ ∀ ξ : ℂ,
        ((Z).localTriv i).coordChangeL ℂ ((Z).localTriv j) (i.2.proj a) ξ =
          orbitLineMultiplier g (B a) ^ N * ξ := by
  obtain ⟨g, A, B, hg, ha, hA, hB, htr, hl⟩ :=
    i.2.exists_orbitLineTransition_eq_pow j.2 hN hh hz hv he
  refine ⟨g, A, B, hg, ha, hA, hB, htr, ?_⟩
  filter_upwards [hl] with a h
  obtain ⟨hi, hj, hp, hpow⟩ := h
  have hq : i.2.proj a ∈ i.2.V ∩ j.2.V := by
    rw [← i.2.image_proj, ← j.2.image_proj]
    exact ⟨⟨a, hi, rfl⟩, ⟨A a, hj, hp.symm⟩⟩
  refine ⟨hp, fun ξ ↦ ?_⟩
  rw [hw.orbitLineBundleCore_coordChangeL u hgen t hh hN hcharts i j hq, hpow]

example (i : Idx) (q : Q) (v₁ v₂ : (Z).Fiber q) :
    (H q).inner v₁ v₂ = (i.2.orbitLinePowerMetric N q : ℂ) *
      (conj ((Z).localTriv i ⟨q, v₁⟩).2 * ((Z).localTriv i ⟨q, v₂⟩).2) :=
  hw.orbitLineHermitian_eq u hgen t hh hN hcharts i q v₁ v₂

example {S : Type*} [TopologicalSpace S] {b : S → Q} {v₁ v₂ : ∀ s, (Z).Fiber (b s)}
    (h₁ : Continuous (fun s ↦ (⟨b s, v₁ s⟩ : (Z).TotalSpace)))
    (h₂ : Continuous (fun s ↦ (⟨b s, v₂ s⟩ : (Z).TotalSpace))) :
    Continuous (fun s ↦ (H (b s)).inner (v₁ s) (v₂ s)) :=
  hw.continuous_orbitLineHermitian u hgen t hh hN hcharts h₁ h₂

example : Continuous (hw.orbitLineNormSq u hgen t hh hN hcharts) :=
  (hw.orbitLineNormSq u hgen t hh hN hcharts).continuous

example (p : (Z).TotalSpace) :
    hw.orbitLineNormSq u hgen t hh hN hcharts p = ((H p.1).inner p.2 p.2).re :=
  hw.orbitLineNormSq_eq_re_inner u hgen t hh hN hcharts p

example (i : Idx) (p : (Z).TotalSpace) :
    hw.orbitLineNormSq u hgen t hh hN hcharts p =
      i.2.orbitLinePowerMetric N p.1 * ‖((Z).localTriv i p).2‖ ^ 2 :=
  hw.orbitLineNormSq_eq u hgen t hh hN hcharts i p

example {q : Q} {v : (Z).Fiber q} (hv : v ≠ 0) :
    0 < hw.orbitLineNormSq u hgen t hh hN hcharts ⟨q, v⟩ :=
  hw.orbitLineNormSq_pos u hgen t hh hN hcharts hv

example (i : Idx) {z : E} (hz : z ∈ i.2.U) (a : ℂ) :
    hw.orbitLineNormSq u hgen t hh hN hcharts
      ⟨i.2.proj z, ((Z).localTriv i).symm (i.2.proj z) a⟩ =
        i.2.orbitLineMetric z ^ N * ‖a‖ ^ 2 :=
  hw.orbitLineNormSq_symm_proj u hgen t hh hN hcharts i hz a

end

-- The exponent is fixed from the compact regular level before choosing
-- any charts. Use the actual finite chart theorem to obtain the cover.
include hh in
example [T2Space X] [PreconnectedSpace X] [FaithfulSMul Circle X]
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) u t)
    (hc : IsCompact {b | u b = t}) :
    ∃ N : ℕ, 0 < N ∧ (∀ (p : L) (g : Circle), g • p = p → g ^ N = 1) ∧
      ∃ (A : VectorBundleCore ℂ Q ℂ Idx) (h : C(A.TotalSpace, ℝ)),
        (∀ i, (A.localTriv i).baseSet = i.2.V) ∧
        (∀ i j, ∀ q ∈ i.2.V ∩ j.2.V, ∀ a : ℂ,
          (A.localTriv i).coordChangeL ℂ (A.localTriv j) q a =
            i.2.orbitLineTransition j.2 N q * a) ∧
        (∀ q, Module.finrank ℂ (A.Fiber q) = 1) ∧
        (∀ q, ∀ v : A.Fiber q, v ≠ 0 → 0 < h ⟨q, v⟩) ∧
        ∀ i, ∀ z ∈ i.2.U, ∀ a : ℂ, h ⟨i.2.proj z, (A.localTriv i).symm (i.2.proj z) a⟩ =
          i.2.orbitLineMetric z ^ N * ‖a‖ ^ 2 := by
  obtain ⟨N, hpos, hN⟩ := hw.exists_pow_eq_one_circleLevel u hgen t hreg hc
  have hcharts := hw.nonempty_circleQuotientChart u hgen hh t hreg
  refine ⟨N, hpos, hN, hw.orbitLineBundleCore u hgen t hh hN hcharts,
    hw.orbitLineNormSq u hgen t hh hN hcharts,
    hw.orbitLineBundleCore_baseSet u hgen t hh hN hcharts,
    fun i j q hq ↦ hw.orbitLineBundleCore_coordChangeL u hgen t hh hN hcharts i j hq,
    hw.finrank_orbitLineBundleCore_fiber u hgen t hh hN hcharts,
    fun q v hv ↦ hw.orbitLineNormSq_pos u hgen t hh hN hcharts hv, ?_⟩
  exact fun i z hz ↦ hw.orbitLineNormSq_symm_proj u hgen t hh hN hcharts i hz

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.orbitLineBundleCore
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.orbitLineBundleCore_baseSet
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.orbitLineBundleCore_coordChangeL
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.finrank_orbitLineBundleCore_fiber
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.orbitLineHermitian
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.orbitLineHermitian_eq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.continuous_orbitLineHermitian
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.orbitLineNormSq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.orbitLineNormSq_eq_re_inner
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.orbitLineNormSq_eq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.orbitLineNormSq_pos
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.orbitLineNormSq_symm_proj
