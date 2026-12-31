module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitLinePower
import LeanGeometry.Bridges.Kahler.ShrinkerSolitonCircle
import Mathlib.Util.AssertNoSorry

open KAWA Filter MulAction LeanGeometry.Kahler
open LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
open scoped ContDiff Manifold Topology

section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' x'' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)
    (D : hw.CircleQuotientChart u hgen t x') (F : hw.CircleQuotientChart u hgen t x'')

local notation "L" => (hw.circleLevel u hgen t)
local notation "Q" => (orbitRel.Quotient Circle L)
local notation "E" => (Fin (n - 1) → ℂ)
local notation "K" => 𝓘(ℂ, E)

example [T2Space X] (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) u t)
    (hc : IsCompact {b | u b = t}) :
    ∃ N : ℕ, 0 < N ∧ ∀ (p : L) (g : Circle), g • p = p → g ^ N = 1 :=
  hw.exists_pow_eq_one_circleLevel u hgen t hreg hc

example (N : ℕ) (q : Q) : C.orbitLineTransition D N q ≠ 0 :=
  C.orbitLineTransition_ne_zero D N q

example (N : ℕ) (q : Q) : 0 < C.orbitLinePowerMetric N q :=
  C.orbitLinePowerMetric_pos N q

example (N : ℕ) {z : E} (hz : z ∈ C.U) :
    C.orbitLinePowerMetric N (C.proj z) = C.orbitLineMetric z ^ N :=
  C.orbitLinePowerMetric_proj N hz

example (N : ℕ) {z : E} (hz : z ∈ C.U) :
    ContDiffAt ℝ ∞ (C.orbitLinePowerMetric N ∘ C.proj) z :=
  C.contDiffAt_orbitLinePowerMetric_proj N hz

example (N : ℕ) : ContinuousOn (C.orbitLinePowerMetric N) C.V :=
  C.continuousOn_orbitLinePowerMetric N

example (N : ℕ) (q : Q) :
    C.orbitLinePowerMetric N q =
      ‖C.orbitLineTransition D N q‖ ^ 2 * D.orbitLinePowerMetric N q :=
  C.orbitLinePowerMetric_transition D N q

variable {N : ℕ} (hN : ∀ (p : hw.circleLevel u hgen t) (g : Circle), g • p = p → g ^ N = 1)

include hN

example {z v : E} {g : Circle} (hz : z ∈ C.U) (hv : v ∈ D.U) (hg : g • C.σ z = D.σ v) :
    C.orbitLineTransition D N (C.proj z) =
      ((g : ℂ) * Real.exp (D.y (t, v) - C.y (t, z))) ^ N :=
  C.orbitLineTransition_proj D hN hz hv hg

-- Two unrelated choices of lifts and rotations over the same orbit.
example {z v z' v' : E} {g g' : Circle}
    (hz : z ∈ C.U) (hv : v ∈ D.U) (hg : g • C.σ z = D.σ v)
    (hz' : z' ∈ C.U) (hv' : v' ∈ D.U) (hg' : g' • C.σ z' = D.σ v')
    (he : C.proj z = C.proj z') :
    ((g : ℂ) * Real.exp (D.y (t, v) - C.y (t, z))) ^ N =
      ((g' : ℂ) * Real.exp (D.y (t, v') - C.y (t, z'))) ^ N := by
  rw [← C.orbitLineTransition_proj D hN hz hv hg,
    ← C.orbitLineTransition_proj D hN hz' hv' hg', he]

example {q : Q} (hq : q ∈ C.V) : C.orbitLineTransition C N q = 1 :=
  C.orbitLineTransition_self hN hq

example {q : Q} (hc : q ∈ C.V) (hd : q ∈ D.V) (hf : q ∈ F.V) :
    D.orbitLineTransition F N q * C.orbitLineTransition D N q = C.orbitLineTransition F N q :=
  C.orbitLineTransition_cocycle D F hN hc hd hf

example {z v : E} {g : Circle} {b : ℂ}
    (hz : z ∈ C.U) (hv : v ∈ D.U) (hy : D.y (t, v) = C.y (t, z) + b.im)
    (hg : g • C.σ z = Circle.exp b.re • D.σ v) :
    C.orbitLineTransition D N (C.proj z) = orbitLineMultiplier g b ^ N :=
  C.orbitLineTransition_eq_pow D hN hz hv hy hg

variable (hh : ∀ g : Circle,
  ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun b : X ↦ g • b))

include hh

example {z v : E} (hz : z ∈ C.U) (hv : v ∈ D.U) (he : C.proj z = D.proj v) :
    ∃ (g : Circle) (A : E → E) (B : E → ℂ),
      g • C.σ z = D.σ v ∧ A z = v ∧ IsLocalDiffeomorphAt K K ω A z ∧ ContDiffAt ℂ ω B z ∧
      (∀ᶠ p in 𝓝 (C.y (t, z) • Complex.I, z),
        D.box.symm (g • C.F p) = (p.1 + B p.2, A p.2)) ∧
      ∀ᶠ a in 𝓝 z, a ∈ C.U ∧ A a ∈ D.U ∧ C.proj a = D.proj (A a) ∧
        C.orbitLineTransition D N (C.proj a) = orbitLineMultiplier g (B a) ^ N :=
  C.exists_orbitLineTransition_eq_pow D hN hh hz hv he

example {z : E} (hz : z ∈ C.U) (hd : C.proj z ∈ D.V) :
    ContDiffAt ℂ ω (C.orbitLineTransition D N ∘ C.proj) z :=
  C.contDiffAt_orbitLineTransition_proj D hN hh hz hd

example : ContinuousOn (C.orbitLineTransition D N) (C.V ∩ D.V) :=
  C.continuousOn_orbitLineTransition D hN hh

end

-- On the actual soliton circle, fix a single positive exponent on each
-- sufficiently small regular level before choosing any of its charts.
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [T3Space X] [ConnectedSpace X] [NoncompactSpace X]
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "W" => (Fin n → ℂ)

example (hs : IsKahlerRicciShrinker w f a) :
    ∃ (_ : MulAction Circle X) (_ : ContinuousSMul Circle X) (u : C^∞⟮𝓘(ℝ, W), X; ℝ⟯)
        (hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
          HasDerivAt (fun s ↦ q.val (Circle.exp s • b))
            (Complex.I • hs.positive.chartGradient u q (q.val b)) 0),
    ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ, TauCeti.IsRegularValue 𝓘(ℝ, W) 𝓘(ℝ) u t ∧
      IsConnected {b | u b = t} ∧
      ∃ N : ℕ, 0 < N ∧
        (∀ x : hs.positive.circleLevel u hgen t,
          Nonempty (hs.positive.CircleQuotientChart u hgen t x)) ∧
        ∀ (x y z : hs.positive.circleLevel u hgen t)
          (C : hs.positive.CircleQuotientChart u hgen t x)
          (D : hs.positive.CircleQuotientChart u hgen t y)
          (F : hs.positive.CircleQuotientChart u hgen t z),
          ContinuousOn (C.orbitLineTransition D N) (C.V ∩ D.V) ∧
          ∀ q ∈ C.V ∩ D.V ∩ F.V,
            D.orbitLineTransition F N q * C.orbitLineTransition D N q =
              C.orbitLineTransition F N q := by
  obtain ⟨A, hc, u, hgen, hfaith, hh, -, -, -, -, -, -, -, -, δ, hδ, hreg⟩ :=
    hs.exists_regular_hamiltonian_circle
  refine ⟨A, hc, u, hgen, δ, hδ, fun t ht ↦ ?_⟩
  obtain ⟨hr, hK, hconn, -, -⟩ := hreg t ht
  obtain ⟨N, hpos, hN⟩ := hs.positive.exists_pow_eq_one_circleLevel u hgen t hr hK
  refine ⟨hr, hconn, N, hpos, hs.positive.nonempty_circleQuotientChart u hgen hh t hr,
    fun x y z C D F ↦ ⟨C.continuousOn_orbitLineTransition D hN hh, ?_⟩⟩
  rintro q ⟨⟨hC, hD⟩, hF⟩
  exact C.orbitLineTransition_cocycle D F hN hC hD hF

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_pow_eq_one_circleLevel
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLineTransition
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLinePowerMetric
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLineTransition_ne_zero
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLinePowerMetric_pos
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLinePowerMetric_proj
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.contDiffAt_orbitLinePowerMetric_proj
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.continuousOn_orbitLinePowerMetric
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLinePowerMetric_transition
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLineTransition_proj
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLineTransition_self
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLineTransition_cocycle
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitLineTransition_eq_pow
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.exists_orbitLineTransition_eq_pow
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.contDiffAt_orbitLineTransition_proj
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.continuousOn_orbitLineTransition
