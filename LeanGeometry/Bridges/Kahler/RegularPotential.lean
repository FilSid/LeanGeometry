module

public import LeanGeometry.Bridges.Kahler.WeakPotentialTests
public import LeanGeometry.Geometry.Kahler.ChartSolitonPotential
import LeanGeometry.Bridges.Kahler.WeakPotential

/-! # A bounded classical representative on the regular locus

Test the current on the open regular charts in the Euclidean model.
The soliton equation supplies a classical comparison solution in each
chart and Weyl's lemma applies to the difference. The representatives
are then glued, preserving the original bound.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Distributions

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)

/-- No smoothness or continuity of the weak potential is assumed. -/
theorem IsPositiveForm.exists_regular_potential (hw : IsPositiveForm w)
    {f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯} (hs : hw.ricci + ddC n X f = w)
    (U : Opens X) (ψ : X → ℝ) {B : ℝ} (hb : ∀ x ∈ U, |ψ x| ≤ B)
    (hψ : IsWeakPotential w U ψ) :
    ∃ g : X → ℝ, ContinuousOn g U ∧ (∀ x ∈ U, |g x| ≤ B) ∧
      (∀ e : Chart n X, (ψ ∘ (euclideanChart e).symm) =ᵐ[
        (MeasureTheory.volume : Measure E).restrict (potentialDomain e U : Set E)] (g ∘ (euclideanChart e).symm)) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
        ContDiffAt ℝ ∞ (g ∘ e.val.symm) z ∧ localDDC (g ∘ e.val.symm) z = w.val e z := by
  apply exists_bounded_representative_of_order (k := ∞) (by simp) w U ψ hb
  intro e
  let q := euclideanModelEquiv n
  let p (z : V) := f (e.val.symm z) - Real.log (metricMatrix w e z).det.re
  have hp : ContDiffOn ℝ ∞ p e.val.target :=
    (hw.chart_soliton_potential hs e).1
  have hs' : ContDiffOn ℝ ∞ (p ∘ q.symm) (potentialDomain e U) :=
    hp.comp q.symm.contDiff.contDiffOn (fun _ hy ↦ hy.1)
  apply exists_contDiffOn_of_weakLevi (hψ e).1 hs' _ (hψ e).2
  intro v y hy
  have hz : q.symm y ∈ e.val.target := hy.1
  have ht := weakLevi_coordinates ((hp.contDiffAt (e.val.open_target.mem_nhds hz)).of_le (by simp)) (q.symm v)
  change weakLevi (p ∘ q.symm) (q (q.symm v)) (q (q.symm y)) = _ at ht
  rw [q.apply_symm_apply,q.apply_symm_apply] at ht
  exact ht.trans (congrArg (fun L ↦ L ![q.symm v, Complex.I • q.symm v])
    ((hw.chart_soliton_potential hs e).2 _ hz))

end LeanGeometry.Kahler
