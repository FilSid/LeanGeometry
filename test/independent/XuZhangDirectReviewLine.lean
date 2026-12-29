import LeanGeometry.Bridges.Kahler.DirectImageBundleMetric
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA MeasureTheory Complex Set Function Module
open scoped Manifold ContDiff Topology TensorProduct

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {d n r : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X]
  [TopologicalSpace Y] [ChartedSpace V(d) Y] [IsManifold I(d) ω Y]
  {ι : Chart d Y → Type*} {N : ∀ e, ι e → Type*}
  [∀ e i, TopologicalSpace (N e i)] [∀ e i, ChartedSpace V(r) (N e i)]
  [∀ e i, IsManifold I(r) ω (N e i)] [∀ e i, T2Space (N e i)]
  [∀ e i, CompactSpace (N e i)] [∀ e i, ConnectedSpace (N e i)]
  {b : ∀ e i, ↥(closedForms r (N e i))} {w : ↥(closedForms n X)}

/- Exact L² metric on the base dual canonical line in every chart and patch.
   Hold the identifications fixed before choosing a semipositive twist.
   Check equality for the same multivector and different patch metrics. -/
example (hw : IsPositiveForm w) (hb : ∀ e i, IsPositiveForm (b e i))
    (π : X → Y) (U : ∀ e, ι e → Set V(d)) (P : ∀ e, ι e → V(n) ≃L[ℂ] (V(d) × V(r)))
    (T : ∀ e i, OpenPartialHomeomorph (V(d) × N e i) X)
    (hu : ∀ e, ⋃ i, U e i = e.val.target)
    (hs : ∀ e i, (T e i).source = U e i ×ˢ univ)
    (ht : ∀ e i, (T e i).target = π ⁻¹' (e.val.source ∩ e.val ⁻¹' U e i))
    (heq : ∀ e i x, x ∈ (T e i).target → ((T e i).symm x).1 = e.val (π x))
    (hT : ∀ e i, ContMDiffOn (I(d).prod I(r)) I(n) ω (T e i) (T e i).source)
    (hTi : ∀ e i, ContMDiffOn I(n) (I(d).prod I(r)) ω (T e i).symm (T e i).target) :
    ∃ E : ∀ e i z, z ∈ U e i → Dual ℂ (CanonicalLine d Y (e.val.symm z)) ≃ₗ[ℂ]
          ↥(anticanonicalImage (fun p ↦ T e i (z,p))),
      ∀ (Θ : PositiveVolume n X),
        (∀ (q : Chart n X) z, z ∈ q.val.target → ∀ u, 0 ≤ (ricciVolume Θ).val q z ![u,I • u]) →
        letI : MeasurableSpace X := borel X
        letI : MeasurableSpace Y := borel Y
        ∃ Ω : PositiveVolume d Y,
          (∀ e z, z ∈ e.val.target → ∀ v, 0 ≤ (ricciVolume Ω).val e z ![v,I • v]) ∧
          (∀ e : Chart d Y, let A := euclideanChart e
            (((hw.measureOfVolume Θ).map π).restrict A.source).map A =
              (volume.restrict A.target).withDensity
                (fun q ↦ ENNReal.ofReal (2 ^ d * Ω.density e ((euclideanModelEquiv d).symm q)))) ∧
          ∀ e i j z (hi : z ∈ U e i) (hj : z ∈ U e j) (Γ : PositiveVolume r (N e i))
            (Δ : PositiveVolume r (N e j)) (β : Dual ℂ (CanonicalLine d Y (e.val.symm z))),
            letI : MeasurableSpace (N e i) := borel (N e i)
            letI : MeasurableSpace (N e j) := borel (N e j)
            let H := fun p ↦ anticanonicalNormSq Θ Γ p (T e i (z,p)) ((E e i z hi β).val p)
            let G := fun p ↦ anticanonicalNormSq Θ Δ p (T e j (z,p)) ((E e j z hj β).val p)
            Integrable H ((hb e i).measureOfVolume Γ) ∧ Integrable G ((hb e j).measureOfVolume Δ) ∧
            (∫ p, H p ∂(hb e i).measureOfVolume Γ) = ∫ p, G p ∂(hb e j).measureOfVolume Δ ∧
            (∫ p, H p ∂(hb e i).measureOfVolume Γ) =
              Complex.normSq (β (canonicalFrame e.val (e.val.symm z))) * Ω.density e z := by
  obtain ⟨_,_,E,_,hF⟩ := exists_anticanonicalImage_of_holomorphic_bundle
    hw π hb P U hu T hs hT hTi ht heq
  refine ⟨E,?_⟩
  intro Θ hR
  obtain ⟨Ω,hp,hmap,hM,-⟩ := hF Θ hR
  refine ⟨Ω,hp,hmap,?_⟩
  intro e i j z hi hj Γ Δ β H G
  obtain ⟨h₁,h₂⟩ := hM e i z hi Γ β
  obtain ⟨h₃,h₄⟩ := hM e j z hj Δ β
  refine ⟨h₁,h₃,h₂.trans h₄.symm,h₂.trans ?_⟩
  have hz : z ∈ e.val.target := by rw [← hu e]; exact mem_iUnion.mpr ⟨i,hi⟩
  rw [anticanonicalLineNormSq_chart Ω e (e.val.map_target hz), e.val.right_inv hz]

assert_no_sorry exists_anticanonicalImage_of_holomorphic_bundle
assert_no_sorry anticanonicalLineNormSq_pos
assert_no_sorry anticanonicalLineNormSq_chart
#print axioms exists_anticanonicalImage_of_holomorphic_bundle
#print axioms anticanonicalLineNormSq_pos
#print axioms anticanonicalLineNormSq_chart
