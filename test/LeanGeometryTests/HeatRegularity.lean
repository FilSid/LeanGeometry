module

import LeanGeometry.KahlerRicciFlow.HeatRegularity
import LeanGeometry.KahlerRicciFlow.MetricLinearization
import Mathlib.Util.AssertNoSorry

open KAWA Set
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder

variable {n : ℕ} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => Icc (0 : ℝ) T

example {U : Set V} (ho : IsOpen U) (hT : 0 < T) {f H : V × ℝ → ℝ}
    {A : V × ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ContDiffOn ℝ ∞ A (U ×ˢ J)) (hH : ContDiffOn ℝ ∞ H (U ×ˢ J))
    (hf : ∀ p ∈ U ×ˢ J, ContDiffAt ℝ ∞ (fun z => f (z, p.2)) p.1)
    (hc : ∀ k, ContinuousOn (fun p : V × ℝ =>
      iteratedFDeriv ℝ k (fun z => f (z, p.2)) p.1) (U ×ˢ J))
    (ha : ∀ p ∈ U ×ˢ J, 0 < (A p).det.re)
    (hb : ∀ p ∈ U ×ˢ J, 0 <
      (A p + leviMatrix (fderiv ℝ (fderiv ℝ (fun z => f (z, p.2))) p.1)).det.re)
    (he : ∀ p ∈ U ×ˢ J,
      let B := leviMatrix (fderiv ℝ (fderiv ℝ (fun z => f (z, p.2))) p.1)
      HasDerivWithinAt (fun s => f (p.1, s))
        (H p + Real.log ((A p + B).det.re / (A p).det.re)) J p.2) :
    ContDiffOn ℝ ∞ f (U ×ˢ J) :=
  contDiffOn_of_logDet_evolution ho hT hA hH hf hc ha hb he

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

example (e : Chart n X) {U : Set V} (ho : IsOpen U) (hU : U ⊆ e.val.target)
    (hT : 0 < T) {S : ℝ} (hS : T < S)
    (w₀ χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) {ψ : ℝ → FunR}
    (hψ : SmoothScalarFamily (n := n) (fun p : X × ℝ => ψ p.2 p.1) S)
    (f : X × ℝ → ℝ) :
    let g := fun t : ℝ => w₀ + t • χ + ddC n X (ψ t)
    let u := fun p : V × ℝ => f (e.val.symm p.1, p.2)
    (∀ t ∈ Ico 0 S, IsKahler (g t)) →
    SmoothScalarFamily (n := n) (fun p : X × ℝ =>
      derivWithin (fun r => ψ r p.1) (Ico 0 S) p.2 - kahlerLog (g p.2) Ω p.1) S →
    (∀ p ∈ U ×ˢ J, ContDiffAt ℝ ∞ (fun y => u (y, p.2)) p.1) →
    (∀ k, ContinuousOn (fun p : V × ℝ =>
      iteratedFDeriv ℝ k (fun y => u (y, p.2)) p.1) (U ×ˢ J)) →
    (∀ p ∈ U ×ˢ J,
      let A := metricMatrix (g p.2) e p.1
      let Y := chartLevi (fun y => f (y, p.2)) e p.1
      let x := e.val.symm p.1
      (A + Y).PosDef ∧ HasDerivWithinAt (fun r => ψ r x + f (x, r))
        (kahlerLog (g p.2) Ω x + Real.log ((A + Y).det.re / A.det.re)) J p.2) →
    ContDiffOn ℝ ∞ (fun p => ψ p.2 (e.val.symm p.1) + u p) (U ×ˢ J) :=
  contDiffOn_chart_of_trial_evolution e ho hU hT hS w₀ χ Ω hψ f

-- Use exactly the time cutoff and sigma-type chart points of the linear-heat reduction.
set_option maxHeartbeats 1000000 in
example {s : Finset X} (e : X → Chart n X) (K : X → Set V) (i : ↥s)
    (hK : K i ⊆ (e i).val.target) (hT : 0 < T) (hT' : T < 1) {S : ℝ} (hS : 1 < S)
    (w₀ χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) {ψ : ℝ → FunR}
    (hψ : SmoothScalarFamily (n := n) (fun p : X × ℝ => ψ p.2 p.1) S)
    (f : X × ℝ → ℝ) :
    let g := fun t : ℝ => w₀ + t • χ + ddC n X (ψ t)
    let u := fun p : V × ℝ => f ((e i).val.symm p.1, p.2)
    (∀ t ∈ Ico 0 S, IsKahler (g t)) →
    SmoothScalarFamily (n := n) (fun p : X × ℝ =>
      derivWithin (fun r => ψ r p.1) (Ico 0 S) p.2 - kahlerLog (g p.2) Ω p.1) S →
    (∀ p ∈ interior (K i) ×ˢ J, ContDiffAt ℝ ∞ (fun y => u (y, p.2)) p.1) →
    (∀ k, ContinuousOn (fun p : V × ℝ =>
      iteratedFDeriv ℝ k (fun y => u (y, p.2)) p.1) (interior (K i) ×ˢ J)) →
    (∀ p : ChartPoints s K,
      let x := (chartPoint e p).1
      let t := p.2.val.1
      let A := metricMatrix (g t) (e p.1) p.2.val.2
      let Y := chartLevi (fun y => f (y, t)) (e p.1) p.2.val.2
      (A + Y).PosDef ∧ (t ≤ T → HasDerivWithinAt (fun r => ψ r x + f (x, r))
        (kahlerLog (g t) Ω x + Real.log ((A + Y).det.re / A.det.re)) J t)) →
    ContDiffOn ℝ ∞ (fun p => ψ p.2 ((e i).val.symm p.1) + u p) (interior (K i) ×ˢ J) := by
  intro g u hg hH hu hc he
  apply contDiffOn_chart_of_trial_evolution (e i) isOpen_interior
    (interior_subset.trans hK) hT (hT'.trans hS) w₀ χ Ω hψ f hg hH hu hc
  intro p hp
  have h := he ⟨i, (p.2, p.1), ⟨hp.2.1, hp.2.2.trans hT'.le⟩, interior_subset hp.1⟩
  exact ⟨h.1, h.2 hp.2.2⟩

assert_no_sorry KAWA.contDiffOn_of_logDet_evolution
assert_no_sorry KAWA.contDiffOn_chart_of_trial_evolution
