module

import LeanGeometry.Bridges.Kahler.DirectImageBase
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex Set MeasureTheory Function Filter
open scoped ContDiff Manifold ENNReal Topology

section

variable {X Y A : Type*} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]

example (μ : Measure X) (a : OpenPartialHomeomorph Y A)
    {Z : X → Y} (hZ : Measurable Z) {F : X → A} (hF : Measurable F)
    (he : ∀ x, Z x ∈ a.source → F x = a (Z x)) {U : Set A} (hU : MeasurableSet U) :
    (((μ.map Z).restrict a.source).map a).restrict U =
      (μ.restrict (Z ⁻¹' (a.source ∩ a ⁻¹' U))).map F :=
  restrict_map_chart μ a hZ hF he hU

end

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

variable {n d r : ℕ} {X Y ι : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)}
    [TopologicalSpace Y] [ChartedSpace V(d) Y]
    {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace V(r) (N i)]
    [∀ i, IsManifold I(r) ω (N i)] [∀ i, T2Space (N i)] [∀ i, CompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)] {b : ∀ i, ↥(closedForms r (N i))}

example (hw : IsPositiveForm w)
    (Z : X → Y) (hZ : @Measurable X Y (borel X) (borel Y) Z) (e : Chart d Y)
    (hb : ∀ i, IsPositiveForm (b i)) (P : ι → V(n) ≃L[ℂ] (V(d) × V(r)))
    (U : ι → Set V(d)) (hcover : ⋃ i, U i = e.val.target)
    (T : ∀ i, OpenPartialHomeomorph (V(d) × N i) X)
    (hs : ∀ i, (T i).source = U i ×ˢ univ)
    (hT : ∀ i, ContMDiffOn (I(d).prod I(r)) I(n) ω (T i) (T i).source)
    (hR : ∀ i, ContMDiffOn I(n) (I(d).prod I(r)) ω (T i).symm (T i).target)
    (ht : ∀ i, (T i).target = Z ⁻¹' (e.val.source ∩ e.val ⁻¹' U i))
    (hbase : ∀ i, ∀ x ∈ (T i).target, ((T i).symm x).1 = e.val (Z x)) :
    ∃ C : ι → ℝ, (∀ i, 0 < C i) ∧ ∀ Θ : PositiveVolume n X,
      (∀ (q : Chart n X) z, z ∈ q.val.target → Z (q.val.symm z) ∈ e.val.source →
        ∀ u, 0 ≤ (ricciVolume Θ).val q z ![u,I • u]) →
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace Y := borel Y
      let a := euclideanChart e
      ∃ m : V(d) → ℝ, ContDiffOn ℝ ∞ m e.val.target ∧
        (∀ y ∈ e.val.target, 0 < m y ∧ ∀ v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v,I • v])) ∧
        (∀ i, letI : MeasurableSpace (N i) := borel (N i)
          ∀ y (hy : y ∈ U i),
          m y = C i * ((hb i).measureOfVolume (directFiberVolume (P i) (T i) (hT i)
            (hR i) Θ y (fun x ↦ by rw [hs i]; exact ⟨hy,trivial⟩))).real univ) ∧
        (((hw.measureOfVolume Θ).map Z).restrict a.source).map a =
          (volume.restrict a.target).withDensity
            (fun p ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm p))) :=
  exists_directImage_of_chart hw Z hZ e hb P U hcover T hs hT hR ht hbase

assert_no_sorry LeanGeometry.Kahler.restrict_map_chart
assert_no_sorry LeanGeometry.Kahler.exists_directImage_of_chart
