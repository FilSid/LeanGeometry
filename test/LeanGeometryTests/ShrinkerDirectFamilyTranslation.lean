module

import LeanGeometry.Geometry.Kahler.DirectFamilyTranslation
import Mathlib.Util.AssertNoSorry

/-! # Trivialization without a metric product assumption -/

open KAWA Function LeanGeometry.Kahler
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "N(" Z ")" => {x // Z x = 0}
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X]

example
    (Z : X → V(d)) (hZ : ContMDiff I(n) I(d) ω Z)
    [ChartedSpace V(r) N(Z)] [IsManifold I(r) ω N(Z)]
    {P : V(n) ≃L[ℂ] (V(d) × V(r))}
    (Q : Chart r N(Z) → OpenPartialHomeomorph X V(n))
    (hQ : ∀ e, IsFiberSlice Z 0 P (Q e) e.val)
    (A B : V(d) → X → X) (hcA : Continuous (uncurry A)) (hcB : Continuous (uncurry B))
    (hAB : ∀ y x, A y (B y x) = x) (hBA : ∀ y x, B y (A y x) = x)
    (hZA : ∀ y x, Z (A y x) = Z x + y) (hZB : ∀ y x, Z (B y x) = Z x - y)
    (ha : ∀ y (e q : Chart n X) z, z ∈ e.val.target → A y (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℂ ω (fun p : V(d) × V(n) ↦ q.val (A p.1 (e.val.symm p.2))) (y,z))
    (hb : ∀ y (e q : Chart n X) z, z ∈ e.val.target → B y (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℂ ω (fun p : V(d) × V(n) ↦ q.val (B p.1 (e.val.symm p.2))) (y,z)) :
    ∃ T : V(d) × N(Z) ≃ₜ X, (∀ y x, T (y,x) = A y x.val) ∧
      (∀ y x, Z (T (y,x)) = y) ∧ (∀ x, (T.symm x).2.val = B (Z x) x) ∧
      ContMDiff (I(d).prod I(r)) I(n) ω T ∧ ContMDiff I(n) (I(d).prod I(r)) ω T.symm :=
  exists_trivialization_of_translations Z hZ Q hQ A B hcA hcB hAB hBA hZA hZB ha hb

assert_no_sorry LeanGeometry.Kahler.exists_trivialization_of_translations
