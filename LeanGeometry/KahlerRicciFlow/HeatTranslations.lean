module

public import LeanGeometry.KahlerRicciFlow.HeatExtension
public import LeanGeometry.Analysis.PDE.TranslationJets

/-!
# Smooth spatial dependence by translations in the trial problem

The trial equation and smooth dependence of translated time curves imply
ambient joint regularity, including the initial time. No derivative of the
variation beyond the Hessian appearing in the equation is input.
-/

public section
namespace KAWA
open Matrix Set Filter LeanGeometry
open scoped Manifold Topology ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K : X → Set (Fin n → ℂ)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

set_option maxHeartbeats 1400000 in
/-- Smooth dependence on small spatial shifts gives the smooth scalar
family needed for recovery of a flow from the trial variation. -/
theorem smoothScalarFamily_of_trial_translations {ε S : ℝ}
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
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1 + u p) T := by
  intro g hg hH hd hshift
  refine smoothScalarFamily_of_trial_spatial_jets hT htε hε hS hK hcov w₀ χ Ω hψ u hg hH hd ?_
  intro i hi
  exact spatial_jets_of_translations (u := fun p : V × ℝ ↦ u ((e i).val.symm p.1, p.2))
    (hshift i hi)

variable {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

open scoped NNReal

set_option maxHeartbeats 1600000 in
/-- Continuous translated solutions of smooth parameter equations also
suffice. A small relative perturbation of the isomorphism `D` guarantees
uniqueness of the local implicit branch. -/
theorem smoothScalarFamily_of_implicit_translations {ε S : ℝ} (D : Z ≃L[ℝ] Y)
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
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1 + u p) T := by
  intro g hg hH hd hshift
  refine smoothScalarFamily_of_trial_spatial_jets hT htε hε hS hK hcov w₀ χ Ω hψ u hg hH hd ?_
  intro i hi
  exact spatial_jets_of_implicit_translations
    (u := fun p : V × ℝ ↦ u ((e i).val.symm p.1, p.2)) D (hshift i hi)

end KAWA
