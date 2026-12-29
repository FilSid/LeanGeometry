module

public import LeanGeometry.Bridges.Kahler.ShrinkerMeasureSlice

/-! # Continuous fiber integrals over relatively proper submersions -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X]

/-- A continuous nonnegative weight has continuous integrals against
the relative canonical measures on compact fibers of an adapted
submersion over any open set with compact preimages of compact subsets. -/
theorem continuousOn_lintegral_inducedFiberVolume [T2Space X]
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (q : X → V(d))
    [∀ y : E(d), ChartedSpace V(r) {x // q x = (euclideanModelEquiv d).symm y}]
    [∀ y : E(d), IsManifold I(r) ω {x // q x = (euclideanModelEquiv d).symm y}]
    [∀ y : E(d), SigmaCompactSpace {x // q x = (euclideanModelEquiv d).symm y}]
    (A : ∀ y : E(d), Chart r {x // q x = (euclideanModelEquiv d).symm y} →
      OpenPartialHomeomorph X V(n))
    (hA : ∀ y e, IsFiberSlice q ((euclideanModelEquiv d).symm y) P (A y e) e.val)
    (b : ∀ y : E(d), ↥(closedForms r {x // q x = (euclideanModelEquiv d).symm y}))
    (hb : ∀ y, IsPositiveForm (b y)) (Ω : PositiveVolume n X)
    (z : X → OpenPartialHomeomorph X V(n))
    (hz : ∀ x, x ∈ (z x).source ∧ z x ∈ maximalAtlas I(n) ω X ∧
      ∀ p ∈ (z x).source, (P (z x p)).1 = q p)
    (B : Set E(d)) (hB : IsOpen B)
    (hproper : ∀ K : Set E(d), IsCompact K → K ⊆ B →
      IsCompact ((euclideanModelEquiv d ∘ q) ⁻¹' K))
    (m : X → ℝ) (hm : Continuous m) (hn : ∀ x, 0 ≤ m x) :
    let μ := fun y : E(d) ↦ (hb y).measureOfVolume (inducedFiberVolume Ω (A y) (hA y))
    ContinuousOn (fun y ↦ ∫⁻ x, ENNReal.ofReal (m x.val) ∂μ y) B := by
  intro μ
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace V(n) X
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let F := fun y : E(d) ↦ {x // q x = (euclideanModelEquiv d).symm y}
  let : ∀ y, T2Space (F y) := fun _ ↦ inferInstance
  let : ∀ y, MeasurableSpace (F y) := fun _ ↦ borel _
  let : ∀ y, BorelSpace (F y) := fun _ ↦ ⟨rfl⟩
  let j := fun (y : E(d)) (x : F y) ↦ x.val
  have hj (y : E(d)) (x : F y) : (euclideanModelEquiv d ∘ q) (j y x) = y :=
    (congrArg (euclideanModelEquiv d) x.property).trans ((euclideanModelEquiv d).apply_symm_apply y)
  have hmeas (y : E(d)) : Measurable (j y) := continuous_subtype_val.measurable
  intro y hy
  obtain ⟨K,hK,hKy,hKB⟩ := exists_compact_subset hB hy
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_fiber_lintegral_of_local μ (euclideanModelEquiv d ∘ q) j hj hmeas
    (fun x ↦ ENNReal.ofReal (m x)) hm.measurable.ennreal_ofReal
    ⟨K, mem_interior_iff_mem_nhds.mp hKy, hproper K hK hKB⟩
  intro x
  refine ⟨(z x).source, (z x).open_source, (hz x).1, ?_⟩
  intro φ hφ hc hs
  have h := continuous_lintegral_inducedFiberVolume_of_tsupport P q A hA b hb Ω
    (z x) (hz x).2.1 (hz x).2.2 (m * φ) (hm.mul hφ) hc.mul_left
    (tsupport_mul_subset_right.trans hs)
  simp only [Pi.mul_apply, ENNReal.ofReal_mul (hn _)] at h
  exact h

end LeanGeometry.Kahler
