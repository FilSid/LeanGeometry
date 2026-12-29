module

import LeanGeometry.KahlerRicciFlow.HeatTranslations
import LeanGeometry.KahlerRicciFlow.HeatRecovery
import LeanGeometry.KahlerRicciFlow.HeatFreezing
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Matrix Set Filter
open scoped Manifold Topology ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K : X → Set (Fin n → ℂ)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

assert_no_sorry KAWA.smoothScalarFamily_of_trial_translations

example {ε S : ℝ}
    (hT : 0 < T) (htε : T ≤ ε) (hε : ε ≤ 1) (hS : 1 < S)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hcov : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (w₀ χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) {ψ : ℝ → FunR}
    (hψ : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) S)
    (u : X × ℝ → ℝ) :
    let g := fun t : ℝ ↦ w₀ + t • χ + ddC n X (ψ t)
    (∀ t ∈ Ico 0 S, IsKahler (g t)) →
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦
      derivWithin (fun r ↦ ψ r p.1) (Ico 0 S) p.2 - kahlerLog (g p.2) Ω p.1) S →
    (∀ p : ChartPoints s K,
      let t := p.2.val.1
      let x := (chartPoint e p).1
      let A := metricMatrix (g t) (e p.1) p.2.val.2
      let Y := chartLevi (fun y ↦ u (y,t)) (e p.1) p.2.val.2
      (A + Y).PosDef ∧ (t ≤ ε →
        HasDerivWithinAt (fun r ↦ ψ r x + u (x,r))
          (kahlerLog (g t) Ω x + Real.log ((A + Y).det.re / A.det.re)) (Icc 0 ε) t)) →
    (∀ i ∈ s, ∀ x ∈ interior (K i),
      ∃ G : V → C(↥(Icc (0 : ℝ) T), ℝ), ContDiffAt ℝ ∞ G 0 ∧
        ∀ᶠ a in 𝓝 0, ∀ t : ↥(Icc (0 : ℝ) T), G a t = u ((e i).val.symm (x + a), t.val)) →
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1 + u p) T :=
  smoothScalarFamily_of_trial_translations hT htε hε hS hK hcov w₀ χ Ω hψ u

-- Recover the flow from the trial solution using only a lift of the translations.
set_option maxHeartbeats 1900000 in
example (g₀ : KahlerMetric n X) {c : ℝ} (hc : 0 < c) {ε S : ℝ}
    (hT : 0 < T) (htε : T ≤ ε) (hε : ε ≤ 1) (hS : 1 < S)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hcov : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    {ψ : ℝ → FunR}
    (hψ : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) S)
    (u : X × ℝ → ℝ) (h0 : ∀ x, ψ 0 x + u (x,0) = 0) :
    let g := fun t : ℝ ↦ c • g₀.val + t • (-ricciForm g₀.val g₀.property) + ddC n X (ψ t)
    let Ω := kahlerVolume (c • g₀.val) (g₀.property.smul hc)
    (∀ t ∈ Ico 0 S, IsKahler (g t)) →
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦
      derivWithin (fun r ↦ ψ r p.1) (Ico 0 S) p.2 - kahlerLog (g p.2) Ω p.1) S →
    (∀ p : ChartPoints s K,
      let t := p.2.val.1
      let x := (chartPoint e p).1
      let A := metricMatrix (g t) (e p.1) p.2.val.2
      let Y := chartLevi (fun y ↦ u (y,t)) (e p.1) p.2.val.2
      (A + Y).PosDef ∧ (t ≤ ε →
        HasDerivWithinAt (fun r ↦ ψ r x + u (x,r))
          (kahlerLog (g t) Ω x + Real.log ((A + Y).det.re / A.det.re)) (Icc 0 ε) t)) →
    (∀ i ∈ s, ∀ x ∈ interior (K i),
      ∃ G : V → C(↥(Icc (0 : ℝ) T), ℝ), ContDiffAt ℝ ∞ G 0 ∧
        ∀ᶠ a in 𝓝 0, ∀ t : ↥(Icc (0 : ℝ) T), G a t = u ((e i).val.symm (x + a), t.val)) →
    ∃! w, SolvesKRF (mul_pos (inv_pos.mpr hc) hT) g₀ w := by
  intro g Ω hg hH hd hshift
  have hf := smoothScalarFamily_of_trial_translations hT htε hε hS hK hcov
    (c • g₀.val) (-ricciForm g₀.val g₀.property) Ω hψ u hg hH hd hshift
  exact solvesKRF_of_trial_variation g₀ hc hT htε hε hK hcov ψ u hf h0
    (fun t ht ↦ hg t ⟨ht.1, ht.2.trans ((htε.trans hε).trans_lt hS)⟩) hd

variable {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

open scoped NNReal

assert_no_sorry KAWA.smoothScalarFamily_of_implicit_translations

example {ε S : ℝ} (D : Z ≃L[ℝ] Y)
    (hT : 0 < T) (htε : T ≤ ε) (hε : ε ≤ 1) (hS : 1 < S)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hcov : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (w₀ χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) {ψ : ℝ → FunR}
    (hψ : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) S)
    (u : X × ℝ → ℝ) :
    let g := fun t : ℝ ↦ w₀ + t • χ + ddC n X (ψ t)
    (∀ t ∈ Ico 0 S, IsKahler (g t)) →
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦
      derivWithin (fun r ↦ ψ r p.1) (Ico 0 S) p.2 - kahlerLog (g p.2) Ω p.1) S →
    (∀ p : ChartPoints s K,
      let t := p.2.val.1
      let x := (chartPoint e p).1
      let A := metricMatrix (g t) (e p.1) p.2.val.2
      let Y := chartLevi (fun y ↦ u (y,t)) (e p.1) p.2.val.2
      (A + Y).PosDef ∧ (t ≤ ε →
        HasDerivWithinAt (fun r ↦ ψ r x + u (x,r))
          (kahlerLog (g t) Ω x + Real.log ((A + Y).det.re / A.det.re)) (Icc 0 ε) t)) →
    (∀ i ∈ s, ∀ x ∈ interior (K i),
      ∃ (b : V → Z) (Φ : V × Z → Y) (L : Z →L[ℝ] C(↥(Icc (0 : ℝ) T), ℝ)) (ρ : ℝ≥0),
        ContinuousAt b 0 ∧ ContDiffAt ℝ ∞ Φ (0, b 0) ∧ ρ < 1 ∧
        (∀ z, ‖D.symm (fderiv ℝ Φ (0, b 0) (0, z)) - z‖ ≤ ρ * ‖z‖) ∧
        ∀ᶠ a in 𝓝 0, Φ (a, b a) = Φ (0, b 0) ∧
          ∀ t : ↥(Icc (0 : ℝ) T), L (b a) t = u ((e i).val.symm (x + a), t.val)) →
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1 + u p) T :=
  smoothScalarFamily_of_implicit_translations D hT htε hε hS hK hcov w₀ χ Ω hψ u

omit [CompleteSpace Z] [CompleteSpace Y] in
private def shiftedEquation (D : Z ≃L[ℝ] Y) (T : ℝ) (f : V → ℝ → ℝ) : Prop :=
  ∃ (b : V → Z) (Φ : V × Z → Y) (L : Z →L[ℝ] C(↥(Icc (0 : ℝ) T), ℝ)) (ρ : ℝ≥0),
    ContinuousAt b 0 ∧ ContDiffAt ℝ ∞ Φ (0, b 0) ∧ ρ < 1 ∧
    (∀ z, ‖D.symm (fderiv ℝ Φ (0, b 0) (0, z)) - z‖ ≤ ρ * ‖z‖) ∧
    ∀ᶠ a in 𝓝 0, Φ (a, b a) = Φ (0, b 0) ∧
      ∀ t : ↥(Icc (0 : ℝ) T), L (b a) t = f a t.val

-- The reference isomorphism can be the trial heat operator constructed
-- by solving frozen equations on the same compact pieces.
variable {U : X → Set (Fin n → ℂ)} {α : ℝ}
local notation "J" => Icc (0 : ℝ) 1
local notation "D₀" => (potentialDomain s e K U α)
local notation "G₀" => (chartForcing s e K α)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1200000 in
example (g₀ : KahlerMetric n X) (hα : 0 < α) (hl : α < 1)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) {c : ℝ} (hc : 0 < c) {ε S : ℝ}
    (hT : 0 < T) (htε : T ≤ ε) (hε : ε ≤ 1) (hS : 1 < S)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hcov : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    {ψ : ℝ → FunR}
    (hψ : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) S)
    (u : X × ℝ → ℝ) (h0 : ∀ x, ψ 0 x + u (x,0) = 0) :
    let g := fun t : ℝ ↦ c • g₀.val + t • (-ricciForm g₀.val g₀.property) + ddC n X (ψ t)
    let Ω := kahlerVolume (c • g₀.val) (g₀.property.smul hc)
    (∀ t ∈ Ico 0 S, IsKahler (g t)) →
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦
      derivWithin (fun r ↦ ψ r p.1) (Ico 0 S) p.2 - kahlerLog (g p.2) Ω p.1) S →
    (∀ p : ChartPoints s K,
      let t := p.2.val.1
      let x := (chartPoint e p).1
      let A := metricMatrix (g t) (e p.1) p.2.val.2
      let Y := chartLevi (fun y ↦ u (y,t)) (e p.1) p.2.val.2
      (A + Y).PosDef ∧ (t ≤ ε →
        HasDerivWithinAt (fun r ↦ ψ r x + u (x,r))
          (kahlerLog (g t) Ω x + Real.log ((A + Y).det.re / A.det.re)) (Icc 0 ε) t)) →
    (∀ a : ↥J, ∀ F : ↥G₀, ∃ v : ↥D₀, ∀ p : ChartPoints s K,
      chartHeat (fun q ↦ metricMatrix (g a.val) (e q.1) q.2.val.2) v p =
        F.val.1 (chartPoint e p)) →
    (∀ D : ↥D₀ ≃L[ℝ] ↥G₀,
      (∀ v (p : ChartPoints s K), (D v).val.1 (chartPoint e p) =
        chartHeat (fun q ↦ metricMatrix (g q.2.val.1) (e q.1) q.2.val.2) v p) →
      ∀ i ∈ s, ∀ x ∈ interior (K i), shiftedEquation (Z := ↥D₀) (Y := ↥G₀) D T
        (fun a t ↦ u ((e i).val.symm (x + a), t))) →
    ∃! w, SolvesKRF (mul_pos (inv_pos.mpr hc) hT) g₀ w := by
  intro g Ω hg hH hd hs hshift
  have hw := smoothMetricFamily_of_potential (c • g₀.val) (-ricciForm g₀.val g₀.property) hψ
  have := potentialDomain_complete hcov hα ho hk
  obtain ⟨D, he⟩ := hw.exists_heat_equiv hS
    (fun t ht ↦ hg t ⟨ht.1, ht.2.trans_lt hS⟩) hK hcov ho hk hα hl hs
  have hf := smoothScalarFamily_of_implicit_translations (Z := ↥D₀) (Y := ↥G₀)
    D hT htε hε hS hK hcov
    (c • g₀.val) (-ricciForm g₀.val g₀.property) Ω hψ u hg hH hd (hshift D he)
  exact solvesKRF_of_trial_variation g₀ hc hT htε hε hK hcov ψ u hf h0
    (fun t ht ↦ hg t ⟨ht.1, ht.2.trans ((htε.trans hε).trans_lt hS)⟩) hd

end KAWA
