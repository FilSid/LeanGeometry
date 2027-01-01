module

import LeanGeometry.Ilmanen1995.AnnularCenterEquiv
import Mathlib.Util.AssertNoSorry
namespace LeanGeometryTests.IlmanenAnnularCenterEquiv

open LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    {θ : X → E} {Q : Set E} {q : E} {r : ℝ} {n : ℕ} {ψ : Fin n → 𝔻* → X}

example (hproper : IsProperMap θ)
    (hd : IsDiscrete (θ ⁻¹' Q))
    (hreg : ∀ y ∈ range θ \ Q, (θ ⁻¹' {y}).Finite) :
    ∀ y, (θ ⁻¹' {y}).Finite :=
  finite_fibers_of_proper_of_discrete hproper hd hreg

assert_no_sorry finite_fibers_of_proper_of_discrete

example (hproper : IsProperMap θ)
    (i : Fin n) (hr : 0 < r) (hrad : ∀ j z, ‖θ (ψ j z)-q‖ = r*‖(z:ℂ)‖) :
    ∃ x, θ x = q ∧ x ∈ closure (range (ψ i)) :=
  exists_center_of_radial_annulus hproper i hr hrad

assert_no_sorry exists_center_of_radial_annulus

variable [T2Space X]
example (hproper : IsProperMap θ)
    (hfinite : ∀ y, (θ ⁻¹' {y}).Finite) (hr : 0 < r)
    (he : ∀ j, IsOpenEmbedding (ψ j))
    (hrad : ∀ j z, ‖θ (ψ j z)-q‖ = r*‖(z:ℂ)‖)
    (hd : Pairwise (fun i j ↦ Disjoint (range (ψ i)) (range (ψ j))))
    (hcov : θ ⁻¹' (ball q r \ {q}) = ⋃ j, range (ψ j))
    (i : Fin n) {x : X} (hxq : θ x = q) (hcl : x ∈ closure (range (ψ i)))
    (e : OpenPartialHomeomorph X ℂ) (hx : x ∈ e.source) :
    let G := fun z : ℂ ↦ θ (e.symm (z + e x)) - θ x
    ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y ∈ ball q s \ {q},
      Nat.card ↥((θ ∘ ψ i) ⁻¹' {y}) = Nat.card ↥(ball (0:ℂ) R ∩ G ⁻¹' {y-q}) ∧
        (ball (0:ℂ) R ∩ G ⁻¹' {y-q}).Finite :=
  annular_chart_fibers hproper hfinite hr he hrad hd hcov i hxq hcl e hx

assert_no_sorry annular_chart_fibers

example (hproper : IsProperMap θ)
    (hfinite : (θ ⁻¹' {q}).Finite) (hr : 0 < r)
    (he : ∀ j, IsOpenEmbedding (ψ j))
    (hrad : ∀ j z, ‖θ (ψ j z)-q‖ = r*‖(z:ℂ)‖)
    (hd : Pairwise (fun i j ↦ Disjoint (range (ψ i)) (range (ψ j))))
    (hcov : θ ⁻¹' (ball q r \ {q}) = ⋃ j, range (ψ j))
    (hcharts : ∀ x, θ x = q → ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source) :
    ∃ w : Fin n ≃ ↥(θ ⁻¹' {q}), ∀ i, (w i).val ∈ closure (range (ψ i)) :=
  exists_annular_center_equiv hproper hfinite hr he hrad hd hcov hcharts

assert_no_sorry center_unique_of_annulus
assert_no_sorry exists_annular_center_equiv

end LeanGeometryTests.IlmanenAnnularCenterEquiv
