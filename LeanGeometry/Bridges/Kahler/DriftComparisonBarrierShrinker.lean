module

public import LeanGeometry.Bridges.Kahler.DriftComparisonBarrier
public import LeanGeometry.Geometry.Kahler.RicciShrinker
import LeanGeometry.Geometry.Kahler.DriftBochner
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! # Gradient comparison with a barrier on a Kähler–Ricci shrinker -/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The Dirichlet energy density of a drift eigenfunction is bounded by M P²
if it is integrable, the barrier satisfies L_f P ≤ (a − rate) P wherever
the proposed bound is exceeded, and the bound holds at a single point. -/
theorem IsKahlerRicciShrinker.gradientSq_le_of_eigenfunction_barrier [PreconnectedSpace X]
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a) (F P u : FunR)
    {A M rate : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hF : ∀ t, IsCompact {x | F x ≤ t})
    (hFG : ∀ x, hs.positive.gradientSq F x ≤ A * (1 + F x))
    (hP : ∀ x, 0 < P x)
    (hu : ∀ x, hs.positive.driftLaplacian f u x = -rate * u x)
    (hi : Integrable (hs.positive.gradientSq u) (hs.positive.weightedVolume f))
    (hLP : ∀ x, M * P x ^ 2 < hs.positive.gradientSq u x →
      hs.positive.driftLaplacian f P x ≤ (a - rate) * P x)
    {x₀ : X} (h₀ : hs.positive.gradientSq u x₀ ≤ M * P x₀ ^ 2) :
    ∀ x, hs.positive.gradientSq u x ≤ M * P x ^ 2 := by
  let hw := hs.positive
  let U : FunR := ⟨hw.gradientSq u, hw.gradientSq_contMDiff u⟩
  have hP₂ (x : X) : 0 < P x ^ 2 := pow_pos (hP x) _
  let v : FunR := ⟨fun x ↦ U x / P x ^ 2,
    U.contMDiff.div₀ (P.contMDiff.pow 2) (fun x ↦ (hP₂ x).ne')⟩
  have hv (x : X) : 0 ≤ v x := div_nonneg (hw.gradientSq_nonneg u x) (hP₂ x).le
  have hU (x : X) : U x = P x ^ 2 * v x := by
    change U x = P x ^ 2 * (U x / P x ^ 2)
    rw [mul_div_cancel₀ _ (hP₂ x).ne']
  have hV (x : X) : v x ≤ M ↔ hw.gradientSq u x ≤ M * P x ^ 2 :=
    div_le_iff₀ (hP₂ x)
  have hLP' (x : X) (hx : M < v x) : hw.driftLaplacian f P x ≤ (a - rate) * P x :=
    hLP x ((lt_div_iff₀ (hP₂ x)).mp hx)
  have hG : ∀ x, M < v x → hw.gradientSq v x = 0 := fun x hx ↦
    (hw.drift_and_gradientSq_eq_zero_of_comparison_barrier f F P U v hA hF hFG hM hP hv hU
      (hs.driftLaplacian_gradientSq_ge u U (fun _ ↦ rfl) hu) hLP' hi x hx).2
  exact fun x ↦ (hV x).mp (hw.le_of_gradientSq_eq_zero_above v hG ((hV x₀).mpr h₀) x)

end LeanGeometry.Kahler
