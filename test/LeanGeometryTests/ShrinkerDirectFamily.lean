module

import LeanGeometry.Bridges.Kahler.DirectFamily
import Mathlib.Util.AssertNoSorry

/-! # Compact families and holomorphic translations -/

open KAWA LeanGeometry.Kahler MeasureTheory Function Set
open scoped ContDiff Manifold ENNReal

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
local notation "N(" Z ")" => {x // Z x = 0}
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w)

example
    {N : Type*} [TopologicalSpace N] [ChartedSpace V(r) N] [IsManifold I(r) ω N]
    [T2Space N] [CompactSpace N] {b : ↥(closedForms r N)} (hb : IsPositiveForm b)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (T : V(d) × N ≃ₜ X)
    (hT : ContMDiff (I(d).prod I(r)) I(n) ω T)
    (hR : ContMDiff I(n) (I(d).prod I(r)) ω T.symm)
    (Z : X → V(d)) (hbase : ∀ y x, Z (T (y,x)) = y) :
    ∃ C : ℝ, 0 < C ∧ ∀ Θ : PositiveVolume n X, ∃ Ω : V(d) → PositiveVolume r N,
      (∀ y (e : Chart r N) (v : V(r)), v ∈ e.val.target →
        ∀ q : Chart n X, T (y,e.val.symm v) ∈ q.val.source →
          let F := fun p : V(d) × V(r) ↦ q.val (T (p.1,e.val.symm p.2))
          ContDiffAt ℂ ω F (y,v) ∧
            (Ω y).density e v =
              Complex.normSq (fderiv ℂ (F ∘ P) (P.symm (y,v))).toLinearMap.det *
                Θ.density q (F (y,v))) ∧
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace N := borel N
      (hw.measureOfVolume Θ).map (euclideanModelEquiv d ∘ Z) =
        (volume : Measure E(d)).withDensity (fun y ↦ ENNReal.ofReal
          (C * (hb.measureOfVolume (Ω ((euclideanModelEquiv d).symm y))).real univ)) :=
  exists_directFamily_of_compact_trivialization hw hb P T hT hR Z hbase

example
    (Z : X → V(d)) (hZ : ContMDiff I(n) I(d) ω Z)
    [ChartedSpace V(r) N(Z)] [IsManifold I(r) ω N(Z)] [CompactSpace N(Z)]
    {P : V(n) ≃L[ℂ] (V(d) × V(r))}
    (Q : Chart r N(Z) → OpenPartialHomeomorph X V(n))
    (hQ : ∀ e, IsFiberSlice Z 0 P (Q e) e.val)
    {b : ↥(closedForms r N(Z))} (hb : IsPositiveForm b)
    (A B : V(d) → X → X) (hcA : Continuous (uncurry A)) (hcB : Continuous (uncurry B))
    (hAB : ∀ y x, A y (B y x) = x) (hBA : ∀ y x, B y (A y x) = x)
    (hZA : ∀ y x, Z (A y x) = Z x + y) (hZB : ∀ y x, Z (B y x) = Z x - y)
    (ha : ∀ y (e q : Chart n X) z, z ∈ e.val.target → A y (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℂ ω (fun p : V(d) × V(n) ↦ q.val (A p.1 (e.val.symm p.2))) (y,z))
    (hb' : ∀ y (e q : Chart n X) z, z ∈ e.val.target → B y (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℂ ω (fun p : V(d) × V(n) ↦ q.val (B p.1 (e.val.symm p.2))) (y,z)) :
    ∃ T : V(d) × N(Z) ≃ₜ X, (∀ y x, Z (T (y,x)) = y) ∧ (∀ y x, T (y,x) = A y x.val) ∧
      ∃ Ω : V(d) → PositiveVolume r N(Z),
        (∀ y (e : Chart r N(Z)) (v : V(r)), v ∈ e.val.target →
          ∀ q : Chart n X, T (y,e.val.symm v) ∈ q.val.source →
            let F := fun p : V(d) × V(r) ↦ q.val (T (p.1,e.val.symm p.2))
            ContDiffAt ℂ ω F (y,v) ∧
              (Ω y).density e v =
                Complex.normSq (fderiv ℂ (F ∘ P) (P.symm (y,v))).toLinearMap.det *
                  hw.volume.density q (F (y,v))) ∧
        ∃ C : ℝ, 0 < C ∧
          letI : MeasurableSpace X := borel X
          letI : MeasurableSpace N(Z) := borel N(Z)
          (hw.measureOfVolume hw.volume).map (euclideanModelEquiv d ∘ Z) =
            (volume : Measure E(d)).withDensity (fun y ↦ ENNReal.ofReal
              (C * (hb.measureOfVolume (Ω ((euclideanModelEquiv d).symm y))).real univ)) :=
  exists_directFamily_of_translations hw Z hZ Q hQ hb A B hcA hcB hAB hBA hZA hZB ha hb'

assert_no_sorry LeanGeometry.Kahler.exists_directFamily_of_compact_trivialization
assert_no_sorry LeanGeometry.Kahler.exists_directFamily_of_translations
