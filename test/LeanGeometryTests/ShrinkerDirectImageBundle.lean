module

import LeanGeometry.Bridges.Kahler.DirectImageBundle
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex Set MeasureTheory Function Filter
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n d r : ℕ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(d) Y] [IsManifold I(d) ω Y]
    {ι : Chart d Y → Type*} {N : ∀ e, ι e → Type*}
    [∀ e i, TopologicalSpace (N e i)] [∀ e i, ChartedSpace V(r) (N e i)]
    [∀ e i, IsManifold I(r) ω (N e i)] [∀ e i, T2Space (N e i)] [∀ e i, CompactSpace (N e i)]
    [∀ e i, ConnectedSpace (N e i)] {b : ∀ e i, ↥(closedForms r (N e i))}

example (hw : IsPositiveForm w) (Z : X → Y)
    (hb : ∀ e i, IsPositiveForm (b e i))
    (P : ∀ e, ι e → V(n) ≃L[ℂ] (V(d) × V(r)))
    (U : ∀ e, ι e → Set V(d)) (hcover : ∀ e, ⋃ i, U e i = e.val.target)
    (T : ∀ e i, OpenPartialHomeomorph (V(d) × N e i) X)
    (hs : ∀ e i, (T e i).source = U e i ×ˢ univ)
    (hT : ∀ e i, ContMDiffOn (I(d).prod I(r)) I(n) ω (T e i) (T e i).source)
    (hR : ∀ e i, ContMDiffOn I(n) (I(d).prod I(r)) ω (T e i).symm (T e i).target)
    (ht : ∀ e i, (T e i).target = Z ⁻¹' (e.val.source ∩ e.val ⁻¹' U e i))
    (hbase : ∀ e i, ∀ x ∈ (T e i).target, ((T e i).symm x).1 = e.val (Z x)) :
    ∃ C : ∀ e, ι e → ℝ, (∀ e i, 0 < C e i) ∧ ∀ Θ : PositiveVolume n X,
      (∀ (q : Chart n X) z, z ∈ q.val.target → ∀ u, 0 ≤ (ricciVolume Θ).val q z ![u,I • u]) →
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace Y := borel Y
      let ν := (hw.measureOfVolume Θ).map Z
      ∃ Ω : PositiveVolume d Y,
        (∀ e, ∀ z ∈ e.val.target, ∀ v, 0 ≤ (ricciVolume Ω).val e z ![v,I • v]) ∧
        (∀ (e : Chart d Y), let a := euclideanChart e
          (ν.restrict a.source).map a = (volume.restrict a.target).withDensity
            (fun q ↦ ENNReal.ofReal (2 ^ d * Ω.density e ((euclideanModelEquiv d).symm q)))) ∧
        (∀ e i, letI : MeasurableSpace (N e i) := borel (N e i)
          ∀ z (hz : z ∈ U e i), 2 ^ d * Ω.density e z =
            C e i * ((hb e i).measureOfVolume (directFiberVolume (P e i) (T e i) (hT e i)
              (hR e i) Θ z (fun x ↦ by rw [hs e i]; exact ⟨hz,trivial⟩))).real univ) ∧
        (∀ [T2Space Y] [SigmaCompactSpace Y] {β : ↥(closedForms d Y)} (hβ : IsPositiveForm β),
          hβ.measureOfVolume Ω = ν) :=
  exists_directImage_of_holomorphic_bundle hw Z hb P U hcover T hs hT hR ht hbase

example [T2Space Y] [SigmaCompactSpace Y] {β : ↥(closedForms d Y)} (hβ : IsPositiveForm β)
    (hw : IsPositiveForm w) (Z : X → Y)
    (hb : ∀ e i, IsPositiveForm (b e i))
    (P : ∀ e, ι e → V(n) ≃L[ℂ] (V(d) × V(r)))
    (U : ∀ e, ι e → Set V(d)) (hcover : ∀ e, ⋃ i, U e i = e.val.target)
    (T : ∀ e i, OpenPartialHomeomorph (V(d) × N e i) X)
    (hs : ∀ e i, (T e i).source = U e i ×ˢ univ)
    (hT : ∀ e i, ContMDiffOn (I(d).prod I(r)) I(n) ω (T e i) (T e i).source)
    (hR : ∀ e i, ContMDiffOn I(n) (I(d).prod I(r)) ω (T e i).symm (T e i).target)
    (ht : ∀ e i, (T e i).target = Z ⁻¹' (e.val.source ∩ e.val ⁻¹' U e i))
    (hbase : ∀ e i, ∀ x ∈ (T e i).target, ((T e i).symm x).1 = e.val (Z x))
    (Θ : PositiveVolume n X)
    (hn : ∀ (q : Chart n X) z, z ∈ q.val.target → ∀ u, 0 ≤ (ricciVolume Θ).val q z ![u,I • u]) :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace Y := borel Y
    ∃ Ω : PositiveVolume d Y, hβ.measureOfVolume Ω = (hw.measureOfVolume Θ).map Z ∧
      ∀ e, ∀ z ∈ e.val.target, ∀ v, 0 ≤ (ricciVolume Ω).val e z ![v,I • v] := by
  obtain ⟨_,_,h⟩ := exists_directImage_of_holomorphic_bundle hw Z hb P U hcover T hs hT hR ht hbase
  obtain ⟨Ω,hcurv,_,_,he⟩ := h Θ hn
  exact ⟨Ω,he hβ,hcurv⟩

assert_no_sorry LeanGeometry.Kahler.exists_directImage_of_holomorphic_bundle
