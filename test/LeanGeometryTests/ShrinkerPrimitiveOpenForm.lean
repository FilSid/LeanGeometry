module

import LeanGeometry.Geometry.Kahler.PrimitiveOpenForm
import Mathlib.Util.AssertNoSorry

/-! # Rescaled metrics on noninvariant open sets -/

open LeanGeometry.Kahler
open KAWA Matrix Filter TopologicalSpace
open scoped Manifold ContDiff ComplexOrder Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR(" Z ")" => C^∞⟮𝓘(ℝ, V), Z; ℝ⟯

noncomputable example (U : Opens X) (p : FunR(X)) : FunR(U) := primitiveOn U p

assert_no_sorry LeanGeometry.Kahler.primitiveOn

example (hw : IsPositiveForm w) (U : Opens X) [hU : Nonempty U] :
    IsPositiveForm (restrictClosed w U) :=
  positive_restrictClosed hw U

assert_no_sorry LeanGeometry.Kahler.positive_restrictClosed

example [IsManifold 𝓘(ℂ, V) ω X]
    (w : ↥(closedForms n X)) (Φ : Flow ℝ X) (a t : ℝ) (p : FunR(X))
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ u v,
      Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z u v =
        Real.exp (-2 * a * t) * w.val e z ![u,v] + localDDC (p ∘ e.val.symm) z ![u,v])
    (U : Opens X) [hU : Nonempty U] (e : Chart n U) (f : Chart n X)
    (hef : e.val = f.val.subtypeRestr hU) {z : V} (hz : z ∈ e.val.target) :
    metricMatrix (Real.exp (-2 * a * t) • restrictClosed w U + ddC n U (primitiveOn U p)) e z =
      rescaledMetricMatrix w Φ a f z t :=
  metricMatrix_restricted_primitive w Φ a t p hd U e f hef hz

assert_no_sorry LeanGeometry.Kahler.metricMatrix_restricted_primitive

example [IsManifold 𝓘(ℂ, V) ω X]
    (hw : IsPositiveForm w) (Φ : Flow ℝ X) (a t : ℝ) (p : FunR(X))
    (hΦ : ∀ (s : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ s (e.val.symm z) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ Φ s ∘ e.val.symm) z)
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ u v,
      Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z u v =
        Real.exp (-2 * a * t) * w.val e z ![u,v] + localDDC (p ∘ e.val.symm) z ![u,v])
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
      Antitone (fun s ↦ Real.exp (-2 * a * s) * pullbackPairing w (Φ s) e z v (Complex.I • v)))
    (U : Opens X) [hU : Nonempty U] :
    let W := restrictClosed w U
    let A := Real.exp (-2 * a * t) • W + ddC n U (primitiveOn U p)
    IsPositiveForm A ∧ (0 ≤ t → ∀ (e : Chart n U) z, z ∈ e.val.target →
      (metricMatrix W e z - metricMatrix A e z).PosSemidef) :=
  positive_restricted_primitive hw Φ a t p hΦ hd hm U

assert_no_sorry LeanGeometry.Kahler.positive_restricted_primitive
