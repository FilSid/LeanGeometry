module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciPairings
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Filter MeasureTheory
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

example {ι : Type*} [Fintype ι]
    (θ : ι → 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)) :
    C.smoothRicciPairing (fun z ↦ ∑ i, θ i z) = ∑ i, C.smoothRicciPairing (θ i) :=
  C.smoothRicciPairing_sum θ

-- The normalized change of cover applies directly to the two pairings.
example [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun y : X ↦ g • y) q b u v = w.val q b ![u, v])
    {θ : 𝓓(C.liftedOverlap D, E [⋀^Fin (m + m)]→L[ℝ] ℂ)}
    {η : 𝓓(D.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)}
    (hθ : ∀ (h : H) (z : E), z ∈ C.liftedOverlap D →
      θ z = (θ (C.ρ h z)).compContinuousLinearMap ((C.ρ h).restrictScalars ℝ))
    (hη : ∀ (h : stabilizer Circle x'.val) (z : E), z ∈ D.liftedOverlap C →
      η z = (η (D.ρ h z)).compContinuousLinearMap ((D.ρ h).restrictScalars ℝ))
    (he : ∀ (A : E → E) (z : E), z ∈ C.liftedOverlap D → A z ∈ D.liftedOverlap C →
      IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω A z → (∀ᶠ y in 𝓝 z, C.proj y = D.proj (A y)) →
      θ z = (η (A z)).compContinuousLinearMap (fderiv ℝ A z)) :
    C.smoothRicciPairing θ = D.smoothRicciPairing η :=
  C.inv_card_smul_integral_pairedWedge_reducedRicci_eq D hh hp hθ hη he
    (complexFrame (m + 1) ∘ Fin.cast (Eq.symm (add_add_add_comm m 1 m 1)))

assert_no_sorry smoothRicciPairing
assert_no_sorry smoothRicciPairing_sum

example {ι : Type*} [Fintype ι]
    (θ : ι → 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)) :
    C.ramificationPairing (fun z ↦ ∑ i, θ i z) = ∑ i, C.ramificationPairing (θ i) :=
  C.ramificationPairing_sum θ

-- Compatible tests give the same normalized pairing on the two covers.
example [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun y : X ↦ g • y) q b u v = w.val q b ![u, v])
    {θ : 𝓓(C.liftedOverlap D, E [⋀^Fin (m + m)]→L[ℝ] ℂ)}
    {η : 𝓓(D.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)}
    (hθ : ∀ (h : H) (z : E), z ∈ C.liftedOverlap D →
      θ z = (θ (C.ρ h z)).compContinuousLinearMap ((C.ρ h).restrictScalars ℝ))
    (hη : ∀ (h : stabilizer Circle x'.val) (z : E), z ∈ D.liftedOverlap C →
      η z = (η (D.ρ h z)).compContinuousLinearMap ((D.ρ h).restrictScalars ℝ))
    (he : ∀ (A : E → E) (z : E), z ∈ C.liftedOverlap D → A z ∈ D.liftedOverlap C →
      IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω A z → (∀ᶠ y in 𝓝 z, C.proj y = D.proj (A y)) →
      θ z = (η (A z)).compContinuousLinearMap (fderiv ℝ A z)) :
    C.ramificationPairing θ = D.ramificationPairing η :=
  C.inv_card_smul_sum_integral_ramification_eq D hh hp hθ hη he

assert_no_sorry ramificationPairing
assert_no_sorry ramificationPairing_sum

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
