module

import LeanGeometry.Bridges.Kahler.PrimitivePairing
import LeanGeometry.Bridges.Kahler.PrimitiveLimit
import Mathlib.Util.AssertNoSorry

/-! The weak limit in every chart comes from the same homogeneous
potential of the global shrinker flow. -/

open LeanGeometry.Kahler
open Filter MeasureTheory TopologicalSpace Set KAWA Real
open scoped Distributions Topology Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "q" => euclideanModelEquiv n

example (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    {a : ℝ} (ha : 0 < a) {U : ℝ → X → ℝ} {g : X → ℝ}
    (hU : TendstoLocallyUniformly U g atTop)
    (e : Chart n X) (v : V)
    (hd : ∀ (s : ℝ) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧
        exp (-2 * a * s) * pullbackPairing w (Φ s) e z v (Complex.I • v) =
          exp (-2 * a * s) * w.val e z ![v,Complex.I • v] +
            localDDC (U s ∘ e.val.symm) z ![v,Complex.I • v])
    (hm : ∀ z, z ∈ e.val.target →
      let H (t : ℝ) := exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t) :
    let D := potentialDomain e ⊤
    let H (t : ℝ) (y : E) := exp (-2 * a * t) *
      pullbackPairing w (Φ t) e ((euclideanModelEquiv n).symm y) v (Complex.I • v)
    let A := fun y ↦ ⨅ t, H t y
    (∀ y ∈ D, 0 ≤ A y ∧ A y ≤ w.val e ((euclideanModelEquiv n).symm y) ![v,Complex.I • v] ∧
      Tendsto (fun t ↦ H t y) atTop (𝓝 (A y))) ∧
      LocallyIntegrableOn A D volume ∧ ∀ η : 𝓓(D, ℝ),
        (∫ y, weakLevi η (q v) y * g ((euclideanChart e).symm y)) = ∫ y, η y * A y :=
  weakLevi_limit_of_rescaled_pullback w Φ ha hU e v hd hm

assert_no_sorry LeanGeometry.Kahler.weakLevi_limit_of_rescaled_pullback

variable [T3Space X] [PreconnectedSpace X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (b : ℝ) (Φ : Flow ℝ X) (G : X → ℝ),
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧ Continuous G ∧
      TendstoLocallyUniformly (fun (t : ℝ) (x : X) ↦ exp (-2 * a * t) * (f (Φ t x) + b)) G atTop ∧
      (∀ t x, G (Φ t x) = exp (2 * a * t) * G x) ∧
      ∀ (e : Chart n X) (v : V),
        let D := potentialDomain e ⊤
        let H (t : ℝ) (y : E) := exp (-2 * a * t) *
          pullbackPairing w (Φ t) e ((euclideanModelEquiv n).symm y) v (Complex.I • v)
        let A := fun y ↦ ⨅ t, H t y
        (∀ y ∈ D, 0 ≤ A y ∧ A y ≤ w.val e ((euclideanModelEquiv n).symm y) ![v,Complex.I • v] ∧
          Tendsto (fun t ↦ H t y) atTop (𝓝 (A y))) ∧
          LocallyIntegrableOn A D volume ∧ ∀ η : 𝓓(D, ℝ),
            (∫ y, weakLevi η (q v) y * (G ((euclideanChart e).symm y) / a)) =
              ∫ y, η y * A y := by
  obtain ⟨b,Φ,G,hγ,_,hG,hlim,hU,hd,_,_,hscale,_,hp⟩ := hs.exists_primitive_limit hR
  refine ⟨b,Φ,G,hγ,hG,hlim,hscale,fun e v ↦ ?_⟩
  refine weakLevi_limit_of_rescaled_pullback w Φ hs.scale_pos hU e v ?_ ?_
  · intro s z hz
    exact ⟨(hd s e z hz).1, (hd s e z hz).2 v (Complex.I • v)⟩
  intro z hz
  exact ⟨(hp e z hz v).1, fun t ↦ ((hp e z hz v).2 t).1⟩
