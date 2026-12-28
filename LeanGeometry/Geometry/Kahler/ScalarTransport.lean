module

public import LeanGeometry.Geometry.Kahler.TransportedVolume
public import LeanGeometry.Geometry.Kahler.PotentialTrace
import Mathlib.Tactic.Ring

/-! # Normalized volume change from the scalar on a gradient orbit

The Jacobian acts on the total volume, while the normalization
compensates for the collapse of r complex directions.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set Real Function
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The exponential of the integrated scalar with a constant shift. -/
@[expose] noncomputable def IsPositiveForm.scalarTransport (hw : IsPositiveForm w)
    (Φ : Flow ℝ X) (b t : ℝ) (x : X) : ℝ :=
  exp (∫ s in 0..t, -2 * (hw.scalar (Φ s x) - b))

/-- A Ricci potential equation gives the normalized ambient Jacobian
at every time. The integer r can be any proposed fiber dimension. -/
theorem IsPositiveForm.scalarTransport_spec (hw : IsPositiveForm w)
    {f : FunR} {a : ℝ} (he : hw.ricci + ddC n X f = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (r : ℕ) :
    let ρ := hw.scalarTransport Φ (a * r)
    Continuous (uncurry ρ) ∧ (∀ t x, 0 < ρ t x) ∧ (∀ x, ρ 0 x = 1) ∧
      (∀ t s x, ρ (t + s) x = ρ t (Φ s x) * ρ s x) ∧
      (∀ t x, HasDerivAt (fun s ↦ ρ s x) (-2 * (hw.scalar (Φ t x) - a * r) * ρ t x) t) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ t,
        (exp (-2 * a * t) ^ r)⁻¹ * (rescaledMetricMatrix w Φ a e z t).det.re =
          ρ t (e.val.symm z) * (metricMatrix w e z).det.re := by
  obtain ⟨ρ,hc,hρ,hp,h₀,hadd,hd,ht⟩ := hw.exists_transported_volume f Φ hγ hreg a (a * r)
  have hQ (x : X) : 2 * (preferredTrace w (ddC n X f).val x - n * a + a * r) =
      -2 * (hw.scalar x - a * r) := by
    rw [hw.preferredTrace_of_ricci_add he]
    ring
  have heq : ρ = hw.scalarTransport Φ (a * r) := by
    funext t x
    rw [hρ,scalarTransport]
    simp_rw [hQ]
  dsimp only
  rw [← heq]
  refine ⟨hc,hp,h₀,hadd,?_,?_⟩
  · intro t x
    rw [← hQ]
    exact hd t x
  intro e z hz t
  rw [← Real.exp_nat_mul,← Real.exp_neg,
    show -((r : ℝ) * (-2 * a * t)) = 2 * (a * r) * t by ring]
  exact ht e z hz t

end LeanGeometry.Kahler
