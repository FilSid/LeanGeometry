module

import LeanGeometry.Bridges.Kahler.FiberVarianceTransportVolume
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Set
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) {φ : FunR} {a : ℝ} (he : hw.ricci + ddC n X φ = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn φ (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (r : ℕ) (t : ℝ) :
    ContMDiff I I ω (Φ t) ∧
      ∃ p : FunR, (∀ x, Real.exp (p x) = hw.scalarTransport Φ (a * r) t x) ∧
        ∀ (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
          let F := q.val ∘ Φ t ∘ e.val.symm
          ∀ u v : V, (ricciVolume (scaleVolume hw.volume p)).val e z ![u,v] =
            hw.ricci.val q (F z) ![fderiv ℂ F z u,fderiv ℂ F z v] :=
  hw.exists_scalarTransport_volume he Φ hγ hreg r t

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_scalarTransport_volume
