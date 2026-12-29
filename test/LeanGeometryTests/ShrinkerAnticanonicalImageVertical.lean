module

import LeanGeometry.Geometry.Kahler.AnticanonicalImageVertical
import Mathlib.Util.AssertNoSorry

/-! # Anticanonical Image Vertical -/

open KAWA LeanGeometry.Kahler Complex Filter Function Matrix IsManifold
open scoped ContDiff Manifold Topology ComplexOrder

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n r d : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(r) N]
    {w : ↥(closedForms n X)}

variable [IsManifold I(n) ω X] [IsManifold I(r) ω N]

example (hw : IsPositiveForm w)
    {ι : N → X} (hc : Continuous ι)
    (hι : ∀ (e : Chart r N) (q : Chart n X) z, z ∈ e.val.target →
      ι (e.val.symm z) ∈ q.val.source →
        ContDiffAt ℂ ω (q.val ∘ ι ∘ e.val.symm) z ∧
        Injective (fderiv ℂ (q.val ∘ ι ∘ e.val.symm) z)) :
    ∃! Γ : PositiveVolume r N, ∀ (e : Chart r N) (q : Chart n X) z, z ∈ e.val.target →
      ι (e.val.symm z) ∈ q.val.source →
        let F := q.val ∘ ι ∘ e.val.symm
        let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
        Γ.density e z = (Jᴴ * metricMatrix w q (F z) * J).det.re :=
  IsPositiveForm.existsUnique_immersionVolume hw hc hι

example (hw : IsPositiveForm w)
    (T : OpenPartialHomeomorph (V(d) × N) X)
    (hT : ContMDiffOn (I(d).prod I(r)) I(n) ω T T.source)
    (hR : ContMDiffOn I(n) (I(d).prod I(r)) ω T.symm T.target)
    (y : V(d)) (hy : ∀ p, (y,p) ∈ T.source) :
    ∃! Γ : PositiveVolume r N, ∀ (e : Chart r N) (q : Chart n X) z, z ∈ e.val.target →
      T (y,e.val.symm z) ∈ q.val.source →
        let F := fun t ↦ q.val (T (y,e.val.symm t))
        let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
        Γ.density e z = (Jᴴ * metricMatrix w q (F z) * J).det.re :=
  IsPositiveForm.existsUnique_directFamilyVerticalVolume hw T hT hR y hy

local notation "Fib(" f "," y ")" => {p // f p = y}
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(d) Y] {f : X → Y} {y : Y}
    {P : V(n) ≃L[ℂ] (V(d) × V(r))}
    [ChartedSpace V(r) Fib(f,y)] [IsManifold I(r) ω Fib(f,y)]

example (hw : IsPositiveForm w)
    (A : Chart r Fib(f,y) → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val) :
    ∃! Γ : PositiveVolume r Fib(f,y), ∀ (e : Chart r Fib(f,y)) (q : Chart n X) z,
      z ∈ e.val.target → (e.val.symm z).val ∈ q.val.source →
        let F := fun t ↦ q.val (e.val.symm t).val
        let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
        Γ.density e z = (Jᴴ * metricMatrix w q (F z) * J).det.re :=
  IsPositiveForm.existsUnique_fiberVerticalVolume hw A hA

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.existsUnique_immersionVolume
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.existsUnique_directFamilyVerticalVolume
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.existsUnique_fiberVerticalVolume
