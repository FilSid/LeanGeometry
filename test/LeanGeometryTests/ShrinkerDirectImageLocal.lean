module

import LeanGeometry.Bridges.Kahler.DirectImageLocal
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex Set MeasureTheory Function Filter
open scoped ContDiff Manifold ENNReal Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

variable {d : ℕ} {ι : Type*}

example (ν : Measure E(d))
    (U : ι → Set V(d)) (D : ι → V(d) → ℝ) (ho : ∀ i, IsOpen (U i))
    (hd : ∀ i, ContDiffOn ℝ ∞ (D i) (U i))
    (hp : ∀ i, ∀ y ∈ U i, 0 < D i y ∧
      ∀ v, 0 ≤ -(localDDC (Real.log ∘ D i) y ![v,I • v]))
    (hμ : let J := (euclideanModelEquiv d).symm
      ∀ i, ν.restrict (J ⁻¹' U i) = (volume.restrict (J ⁻¹' U i)).withDensity
        (fun p ↦ ENNReal.ofReal (D i (J p)))) :
    let J := (euclideanModelEquiv d).symm
    ∃ m : V(d) → ℝ, (∀ i, EqOn m (D i) (U i)) ∧ ContDiffOn ℝ ∞ m (⋃ i, U i) ∧
      (∀ y ∈ ⋃ i, U i, 0 < m y ∧ ∀ v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v,I • v])) ∧
      ν.restrict (J ⁻¹' ⋃ i, U i) = (volume.restrict (J ⁻¹' ⋃ i, U i)).withDensity
        (fun p ↦ ENNReal.ofReal (m (J p))) :=
  exists_semipositive_density_of_open_cover ν U D ho hd hp hμ

variable {n r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)}
    {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace V(r) (N i)]
    [∀ i, IsManifold I(r) ω (N i)] [∀ i, T2Space (N i)] [∀ i, CompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)] {b : ∀ i, ↥(closedForms r (N i))}

example (hw : IsPositiveForm w)
    (hb : ∀ i, IsPositiveForm (b i)) (P : ι → V(n) ≃L[ℂ] (V(d) × V(r)))
    (U : ι → Set V(d)) (T : ∀ i, OpenPartialHomeomorph (V(d) × N i) X)
    (hs : ∀ i, (T i).source = U i ×ˢ univ)
    (hT : ∀ i, ContMDiffOn (I(d).prod I(r)) I(n) ω (T i) (T i).source)
    (hR : ∀ i, ContMDiffOn I(n) (I(d).prod I(r)) ω (T i).symm (T i).target)
    (Z : X → V(d)) (hZ : @Measurable X V(d) (borel X) _ Z)
    (ht : ∀ i, (T i).target = Z ⁻¹' U i)
    (hbase : ∀ i, ∀ x ∈ (T i).target, ((T i).symm x).1 = Z x) :
    ∃ C : ι → ℝ, (∀ i, 0 < C i) ∧ ∀ Θ : PositiveVolume n X,
      (∀ (q : Chart n X) z, z ∈ q.val.target → Z (q.val.symm z) ∈ ⋃ i, U i →
        ∀ u, 0 ≤ (ricciVolume Θ).val q z ![u,I • u]) →
      letI : MeasurableSpace X := borel X
      let J := (euclideanModelEquiv d).symm
      ∃ m : V(d) → ℝ, ContDiffOn ℝ ∞ m (⋃ i, U i) ∧
        (∀ y ∈ ⋃ i, U i, 0 < m y ∧ ∀ v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v,I • v])) ∧
        (∀ i, letI : MeasurableSpace (N i) := borel (N i)
          ∀ y (hy : y ∈ U i),
          m y = C i * ((hb i).measureOfVolume (directFiberVolume (P i) (T i) (hT i)
            (hR i) Θ y (fun x ↦ by rw [hs i]; exact ⟨hy,trivial⟩))).real univ) ∧
        ((hw.measureOfVolume Θ).map (euclideanModelEquiv d ∘ Z)).restrict (J ⁻¹' ⋃ i, U i) =
          (volume.restrict (J ⁻¹' ⋃ i, U i)).withDensity (fun p ↦ ENNReal.ofReal (m (J p))) :=
  exists_directImage_of_locally_trivial hw hb P U T hs hT hR Z hZ ht hbase

assert_no_sorry LeanGeometry.Kahler.exists_semipositive_density_of_open_cover
assert_no_sorry LeanGeometry.Kahler.exists_directImage_of_locally_trivial
