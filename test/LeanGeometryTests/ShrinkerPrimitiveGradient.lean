module

import LeanGeometry.Geometry.Kahler.PrimitiveGradient
import LeanGeometry.Bridges.Kahler.PrimitiveLimit
import Mathlib.Util.AssertNoSorry

/-! The differentiability theorem applies on every chart of one and
the same flow chosen from the shrinker data. -/

open LeanGeometry.Kahler
open Filter Set KAWA Real
open scoped Topology Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {a b : ℝ} {G : X → ℝ} (hG : Continuous G)
    (hlim : ∀ x, Tendsto (fun t ↦ exp (-2 * a * t) * (f (Φ t x) + b)) atTop (𝓝 (G x)))
    (e : Chart n X)
    (hreg : ∀ (t : ℝ) (q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℂ 2 (q.val ∘ Φ t ∘ e.val.symm) z)
    (hm : ∀ z, z ∈ e.val.target → ∀ v : V,
      let H (t : ℝ) := exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t) :
    let F (t : ℝ) (z : V) := exp (-2 * a * t) * (f (Φ t (e.val.symm z)) + b)
    let g := G ∘ e.val.symm
    let B := fun t z u v ↦ exp (-2 * a * t) * pullbackPairing w (Φ t) e z u (Complex.I • v)
    ContDiffOn ℝ 1 g e.val.target ∧
      TendstoLocallyUniformlyOn (fun t ↦ fderiv ℝ (F t)) (fderiv ℝ g) atTop e.val.target ∧
      ∀ z ∈ e.val.target, let Q := hw.chartGradient f e z
        fderiv ℝ g z Q = 2 * a * g z ∧ ∀ v,
          Tendsto (fun t ↦ B t z Q v) atTop (𝓝 (fderiv ℝ g z v)) ∧
          fderiv ℝ g z v ^ 2 ≤ 2 * a * g z * (⨅ t, B t z v v) :=
  hw.contDiffOn_rescaled_limit f Φ hγ hG hlim e hreg hm

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.contDiffOn_rescaled_limit

variable [T3Space X] [PreconnectedSpace X] {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (b : ℝ) (Φ : Flow ℝ X) (G : X → ℝ),
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ t x, G (Φ t x) = exp (2 * a * t) * G x) ∧
      TendstoLocallyUniformly (fun (t : ℝ) (x : X) ↦ exp (-2 * a * t) * (f (Φ t x) + b))
        G atTop ∧
      ∀ e : Chart n X,
        let F (t : ℝ) (z : V) := exp (-2 * a * t) * (f (Φ t (e.val.symm z)) + b)
        let g := G ∘ e.val.symm
        let B := fun t z u v ↦ exp (-2 * a * t) * pullbackPairing w (Φ t) e z u (Complex.I • v)
        ContDiffOn ℝ 1 g e.val.target ∧
          TendstoLocallyUniformlyOn (fun t ↦ fderiv ℝ (F t)) (fderiv ℝ g) atTop e.val.target ∧
          ∀ z ∈ e.val.target, let Q := hs.positive.chartGradient f e z
            fderiv ℝ g z Q = 2 * a * g z ∧ ∀ v,
              Tendsto (fun t ↦ B t z Q v) atTop (𝓝 (fderiv ℝ g z v)) ∧
              fderiv ℝ g z v ^ 2 ≤ 2 * a * g z * (⨅ t, B t z v v) := by
  obtain ⟨b,Φ,G,hγ,hreg,hG,hlim,_,_,_,_,hscale,_,hp⟩ := hs.exists_primitive_limit hR
  refine ⟨b,Φ,G,hγ,hscale,hlim,fun e ↦ ?_⟩
  refine hs.positive.contDiffOn_rescaled_limit f Φ hγ hG ?_ e ?_ ?_
  · intro x
    exact (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
  · exact fun t q z hz hq ↦ (hreg t e q z hz hq).1
  exact fun z hz v ↦ ⟨(hp e z hz v).1, fun t ↦ ((hp e z hz v).2 t).1⟩
