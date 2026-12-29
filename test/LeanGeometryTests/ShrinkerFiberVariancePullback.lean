module

import LeanGeometry.Bridges.Kahler.FiberVariancePullback
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Complex Filter Set
open scoped ContDiff Manifold ComplexOrder ComplexConjugate

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)

example {f : V → ℂ} {z b : V}
    (h : ∀ v : V, fderiv ℝ f z v = ((2 * (star b ⬝ᵥ v).re : ℝ) : ℂ)) :
    barCoeffs f z = b :=
  barCoeffs_eq_of_real_pairing h

example {f : V → ℂ} {z : V}
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (J : Matrix ι (Fin n) ℂ) (Q : ι → ℂ)
    (h : ∀ v : V, fderiv ℝ f z v = ((2 * (star Q ⬝ᵥ (P *ᵥ (J *ᵥ v))).re : ℝ) : ℂ)) :
    barCoeffs f z = Jᴴ *ᵥ (P *ᵥ Q) :=
  barCoeffs_eq_of_curvature_differential hP J Q h

example {P : Matrix ι ι ℂ} (hP : P.PosSemidef)
    (J : Matrix ι (Fin n) ℂ) (Q : ι → ℂ) (v : V) :
    ‖star (Jᴴ *ᵥ (P *ᵥ Q)) ⬝ᵥ v‖ ^ 2 ≤
    (star Q ⬝ᵥ (P *ᵥ Q)).re * (star v ⬝ᵥ ((Jᴴ * P * J) *ᵥ v)).re :=
  curvature_pullback_bound hP J Q v

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)}
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) (S : FunC)
    (P : X → Matrix ι ι ℂ) (J : X → Matrix ι (Fin n) ℂ) (Q : X → ι → ℂ)
    (hreg : ∀ g : X → ℂ, MemLp g 2 (hw.measureOfVolume Ω) →
      (∀ u, (∫ x, conj (g x) * hw.fiberLaplacian Ω u x ∂(hw.measureOfVolume Ω)) = 0) →
      ∃ u : FunC, g =ᵐ[hw.measureOfVolume Ω] (u : X → ℂ))
    (hR : Integrable (fun x ↦ (star (Q x) ⬝ᵥ (P x *ᵥ Q x)).re) (hw.measureOfVolume Ω))
    (hp : ∀ x, (P x).PosSemidef)
    (hRic : ∀ x, let e := achart V x
      metricMatrix (ricciVolume Ω) e (e.val x) = (J x)ᴴ * P x * J x)
    (hS : ∀ x, let e := achart V x
      barCoeffs (S ∘ e.val.symm) (e.val x) = (J x)ᴴ *ᵥ (P x *ᵥ Q x)) :
    let μ := hw.measureOfVolume Ω
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤
      ∫ x, (star (Q x) ⬝ᵥ (P x *ᵥ Q x)).re ∂μ :=
  hw.variance_le_of_pullback_curvature Ω S P J Q hreg hR hp hRic hS

assert_no_sorry LeanGeometry.Kahler.barCoeffs_eq_of_real_pairing
assert_no_sorry LeanGeometry.Kahler.barCoeffs_eq_of_curvature_differential
assert_no_sorry LeanGeometry.Kahler.curvature_pullback_bound
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.variance_le_of_pullback_curvature
