module

import LeanGeometry.Bridges.Kahler.DiracScalarCoercivity
import Mathlib.Util.AssertNoSorry

open KAWA Matrix MeasureTheory Set LeanGeometry.Kahler
open scoped ContDiff Manifold ComplexOrder

private local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

local notation "FunC" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℂ), ℂ⟯

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (ha : 0 < a)
    (hRic : ∀ (e : Chart n X) z, z ∈ e.val.target →
      (metricMatrix (ricciVolume Ω) e z - a • metricMatrix w e z).PosSemidef) (S : FunC) :
    let μ := hw.measureOfVolume Ω
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤
      (∫ x, hw.barEnergy S x ∂μ) / a :=
  hw.variance_le_barEnergy_of_ricciVolume_ge Ω ha hRic S

example (hw : IsPositiveForm w) (ha : 0 < a)
    (hRic : hw.ricci + ddC n X f = a • w) (S : FunC) :
    let μ := hw.weightedVolume f
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤
      (∫ x, hw.barEnergy S x ∂μ) / a :=
  hw.weighted_variance_le_barEnergy_of_ricci_add_ddC_eq ha hRic S

example (hs : IsKahlerRicciShrinker w f a) (S : FunC) :
    let μ := hs.positive.weightedVolume f
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤
      (∫ x, hs.positive.barEnergy S x ∂μ) / a :=
  hs.weighted_variance_le_barEnergy S

example (hw : IsPositiveForm w) (ha : 0 < a)
    (hRic : hw.ricci + ddC n X f = a • w) (u : PolySection hw f) :
    ∃ c : ℂ, (∫ x, ‖u.scalar x - c‖ ^ 2 ∂(hw.weightedVolume f)) ≤
      (∫ x, hw.barEnergy u.scalar x ∂(hw.weightedVolume f)) / a :=
  hw.exists_scalar_coercivity_of_ricci_add_ddC_eq ha hRic u

example (hs : IsKahlerRicciShrinker w f a) (u : PolySection hs.positive f) :
    ∃ c : ℂ, (∫ x, ‖u.scalar x - c‖ ^ 2 ∂(hs.positive.weightedVolume f)) ≤
      (∫ x, hs.positive.barEnergy u.scalar x ∂(hs.positive.weightedVolume f)) / a :=
  hs.exists_scalar_coercivity u

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.variance_le_barEnergy_of_ricciVolume_ge
assert_no_sorry IsKahlerRicciShrinker.weighted_variance_le_barEnergy
assert_no_sorry IsKahlerRicciShrinker.exists_scalar_coercivity

assert_no_sorry IsPositiveForm.weighted_variance_le_barEnergy_of_ricci_add_ddC_eq
assert_no_sorry IsPositiveForm.exists_scalar_coercivity_of_ricci_add_ddC_eq
