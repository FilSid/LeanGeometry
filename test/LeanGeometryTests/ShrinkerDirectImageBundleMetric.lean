module

import LeanGeometry.Bridges.Kahler.DirectImageBundleMetric
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex Set MeasureTheory IsManifold Module
open scoped ContDiff Manifold TensorProduct

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n d r : ℕ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X] [IsManifold I(n) ω X]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(d) Y] [IsManifold I(d) ω Y]
variable [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)}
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
    ∃ κ : ∀ e, ι e → ℝ, (∀ e i, 0 < κ e i) ∧
    ∃ E : ∀ e i z, z ∈ U e i → Dual ℂ (CanonicalLine d Y (e.val.symm z)) ≃ₗ[ℂ]
        ↥(anticanonicalImage (fun p ↦ T e i (z,p))),
      (∀ e i z (hz : z ∈ U e i) β (f : Chart r (N e i)) p, p ∈ f.val.source →
        (E e i z hz β).val p =
          ((κ e i : ℂ) * β (canonicalFrame e.val (e.val.symm z))) •
            (canonicalFrame f.val p ⊗ₜ[ℂ]
              anticanonicalFrame (directFamilyChart (P e i) (T e i) f) (T e i (z,p)))) ∧
      ∀ Θ : PositiveVolume n X,
      (∀ (q : Chart n X) z, z ∈ q.val.target → ∀ u, 0 ≤ (ricciVolume Θ).val q z ![u,I • u]) →
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace Y := borel Y
      let ν := (hw.measureOfVolume Θ).map Z
      ∃ Ω : PositiveVolume d Y,
        (∀ e, ∀ z ∈ e.val.target, ∀ v, 0 ≤ (ricciVolume Ω).val e z ![v,I • v]) ∧
        (∀ (e : Chart d Y), let a := euclideanChart e
          (ν.restrict a.source).map a = (volume.restrict a.target).withDensity
            (fun q ↦ ENNReal.ofReal (2 ^ d * Ω.density e ((euclideanModelEquiv d).symm q)))) ∧
        (∀ e i z (hz : z ∈ U e i) (Γ : PositiveVolume r (N e i)) β,
          letI : MeasurableSpace (N e i) := borel (N e i)
          let H := fun p ↦ anticanonicalNormSq Θ Γ p (T e i (z,p)) ((E e i z hz β).val p)
          Integrable H ((hb e i).measureOfVolume Γ) ∧
            (∫ p, H p ∂(hb e i).measureOfVolume Γ) =
              anticanonicalLineNormSq Ω (e.val.symm z) β) ∧
        (∀ [T2Space Y] [SigmaCompactSpace Y] {γ : ↥(closedForms d Y)} (hγ : IsPositiveForm γ),
          hγ.measureOfVolume Ω = ν) :=
  exists_anticanonicalImage_of_holomorphic_bundle hw Z hb P U hcover T hs hT hR ht hbase

assert_no_sorry LeanGeometry.Kahler.exists_anticanonicalImage_of_holomorphic_bundle
