module

import LeanGeometry.Bridges.Kahler.GlobalMonotonicity
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Util.AssertNoSorry

/-! The same action gives pointwise limits at infinity for the normalized
potential and the actual rescaled pullback on every complex line. -/

open KAWA LeanGeometry.Kahler Filter Real Set Topology
open scoped ContDiff Manifold

private theorem limit_of_decreasing {g : ℝ → ℝ} (h : Antitone g) (hn : ∀ t, 0 ≤ g t) :
    ∃ l : ℝ, 0 ≤ l ∧ Tendsto g atTop (𝓝 l) := by
  have lo : 0 ∈ lowerBounds (range g) := by rintro _ ⟨t,rfl⟩; exact hn t
  exact ⟨_,le_ciInf hn,tendsto_atTop_ciInf h ⟨0,lo⟩⟩

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (v : V) :
    let H (t : ℝ) := exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
    Antitone H ∧ ∃ l : ℝ, 0 ≤ l ∧ Tendsto H atTop (𝓝 l) := by
  obtain ⟨hm,hd'⟩ := hs.antitone_rescaled_pullbackPairing hR Φ hγ hd e hz v
  exact ⟨hm,limit_of_decreasing hm fun t ↦ (hd' t).1⟩

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.antitone_rescaled_pullbackPairing

variable [PreconnectedSpace X]

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (b : ℝ) (Φ : Flow ℝ X),
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ x, ∃ l : ℝ, 0 ≤ l ∧
        Tendsto (fun t ↦ exp (-2 * a * t) * (f (Φ t x) + b)) atTop (𝓝 l)) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
        let G (t : ℝ) := exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
        (∀ t, HasDerivAt G (-2 * exp (-2 * a * t) *
          pullbackPairing hs.positive.ricci (Φ t) e z v (Complex.I • v)) t) ∧
        ∃ l : ℝ, 0 ≤ l ∧ Tendsto G atTop (𝓝 l) := by
  obtain ⟨b,Φ,_,hγ,_,hf,hg⟩ := hs.exists_global_monotonicity hR
  refine ⟨b,Φ,hγ,fun x ↦ limit_of_decreasing (hf x).1 (fun t ↦ ((hf x).2 t).1),?_⟩
  intro e z hz v
  obtain ⟨hG,hd⟩ := hg e z hz v
  exact ⟨fun t ↦ (hd t).2,limit_of_decreasing hG (fun t ↦ (hd t).1)⟩

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_global_monotonicity
