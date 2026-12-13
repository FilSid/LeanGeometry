module

public import LeanGeometry.Ilmanen1995.ImmersedLocalMultiplicityBound
public import LeanGeometry.Ilmanen1995.ImmersedMeasurablePositionSection
public import LeanGeometry.Ilmanen1995.ImmersedImageTangentCone
public import LeanGeometry.Ilmanen1995.ImmersedTransverseOverlap
public import LeanGeometry.Ilmanen1995.MaterialLipschitzImageCover
public import Mathlib.MeasureTheory.Measure.Comap

/-! # The actual position–plane measure of a proper immersion is integral

The approximate tangent condition uses the relative cone criterion
(Mattila, Definition 15.17). The image of a proper smooth immersion
satisfies the stronger local lower and upper density bounds below.
The final representation is an equality on the position–plane space.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

local notation "Plane" => ℝ × ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- The relative cone characterization of an approximate two-plane, with
positive lower and finite upper two-dimensional density bounds. The measure
is the Hausdorff measure restricted to the set whose tangent is identified. -/
@[expose] public def HasApproximateSurfaceTangent (ν : Measure E) (y : E) (P : SurfacePlane E) : Prop :=
  (∃ c C : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
    c ≤ (ν (Metric.ball y r)).toReal / (Real.pi * r^2) ∧
      (ν (Metric.ball y r)).toReal / (Real.pi * r^2) ≤ C) ∧
  ∀ ε > 0, Tendsto (fun r : ℝ ↦
    ν {z ∈ Metric.ball y r | ε * ‖z-y‖ < ‖surfaceVarifoldNormalPosition (z-y,P)‖} /
      ENNReal.ofReal (Real.pi * r^2)) (𝓝[>] 0) (𝓝 0)

/-- A countably two-rectifiable carrier, expressed via Lipschitz
parametrizations of subsets of the parameter plane. -/
@[expose] public def IsCountablySurfaceRectifiable (A : Set E) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (D : ι → Set Plane) (f : ι → Plane → E) (K : ι → ℝ≥0),
    (∀ i, LipschitzOnWith (K i) (f i) (D i)) ∧ μHE[2] (A \ ⋃ i, f i '' D i) = 0

/-- An integral surface varifold. The full position–plane measure is the
graph pushforward of Hausdorff area with positive integer multiplicity
by a measurable approximate-tangent field on a rectifiable carrier. -/
@[expose] public def IsIntegralSurfaceVarifold (W : Measure (SurfaceVarifoldPoint E)) : Prop :=
  W.Regular ∧ ∃ (A : Set E) (θ : E → ℕ) (τ : A → SurfacePlane E),
    MeasurableSet A ∧ IsCountablySurfaceRectifiable A ∧
    Measurable (fun y ↦ (θ y : ℝ≥0∞)) ∧ Measurable τ ∧
    let ν := (μHE[2] : Measure E).restrict A
    let ιA : A → E := Subtype.val
    IsFiniteMeasureOnCompacts ν ∧
    (∀ᵐ y : A ∂(ν.comap ιA), 0 < θ (ιA y) ∧ HasApproximateSurfaceTangent ν (ιA y) (τ y)) ∧
    W = (((ν.withDensity (fun y ↦ (θ y : ℝ≥0∞))).comap ιA).map
      (fun y : A ↦ (ιA y,τ y)))

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [T2Space M] [BorelSpace M] [SecondCountableTopology M]

/-- At an image point whose material sheets have the same plane, that plane
is an approximate tangent of the whole unweighted image. -/
public theorem hasApproximateSurfaceTangent_of_fiber_tangentPlane
    (S : ProperImmersedSurfaceSlice M E) {y : E} (hy : y ∈ range S.position) (P : SurfacePlane E)
    (hGood : ∀ x, S.position x = y → S.tangentPlane x = P) :
    HasApproximateSurfaceTangent ((μHE[2] : Measure E).restrict (range S.position)) y P := by
  refine ⟨S.eventually_imageHausdorff_normalized_bounds hy,?_⟩
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [S.eventually_cone_excess_measure_zero_of_fiber_tangentPlane μHE[2] y P hGood hε]
    with r hr
  rw [hr, div_eq_mul_inv, zero_mul]

set_option maxHeartbeats 1200000 in
/-- The actual joint position–plane measure has a measurable tangent
graph on the closed position image with exactly the material fiber count. -/
public theorem exists_material_integral_representation (S : ProperImmersedSurfaceSlice M E) :
    let A := range S.position
    let ν := (μHE[2] : Measure E).restrict A
    let θ (y : E) := Nat.card ↥(S.position ⁻¹' {y})
    let ιA : A → E := Subtype.val
    MeasurableSet A ∧ IsCountablySurfaceRectifiable A ∧ IsFiniteMeasureOnCompacts ν ∧
      Measurable (fun y ↦ (θ y : ℝ≥0∞)) ∧
      ∃ τ : A → SurfacePlane E, Measurable τ ∧
        (∀ᵐ y : A ∂(ν.comap ιA), 0 < θ (ιA y) ∧ HasApproximateSurfaceTangent ν (ιA y) (τ y)) ∧
        S.varifold = (((ν.withDensity (fun y ↦ (θ y : ℝ≥0∞))).comap ιA).map
          (fun y : A ↦ (ιA y,τ y))) := by
  obtain ⟨σ,hσ,hSection⟩ := S.exists_measurable_position_section
  let A := range S.position
  let ιA : A → E := Subtype.val
  let θ (y : E) := Nat.card ↥(S.position ⁻¹' {y})
  let τ (y : A) := S.tangentPlane (σ y)
  let ν : Measure E := μHE[2].restrict A
  let μ : Measure E := surfaceVarifoldMass S.varifold
  have hA : MeasurableSet A := S.proper.isClosed_range.measurableSet
  have hθ : Measurable (fun y ↦ (θ y : ℝ≥0∞)) :=
    S.surfaceVarifoldMass_eq_withDensity_fiber_card.1
  have hτ : Measurable τ := S.continuous_tangentPlane.measurable.comp hσ
  have hMe : MeasurableEmbedding ιA := MeasurableEmbedding.subtype_coe hA
  have hRect : IsCountablySurfaceRectifiable A := by
    obtain ⟨J,hJ,i,c,r,K,hLip,hCov⟩ := S.exists_countable_lipschitz_image_cover
    exact ⟨J,hJ,(fun j ↦ Metric.closedBall (c j) (r j)),
      (fun j ↦ S.position ∘ S.inverse (i j)),K,(fun j ↦ (hLip j).2.2), by rw [hCov,sdiff_self,measure_empty]⟩
  have hνμ : ν ≤ μ := S.imageHausdorff_le_mass
  have hμMap : S.area.map S.position = μ := S.surfaceVarifoldMass_eq.symm
  have hμfinite : IsFiniteMeasureOnCompacts μ := by
    constructor
    intro K hK
    rw [← hμMap, Measure.map_apply S.proper.continuous.measurable hK.isClosed.measurableSet]
    let : IsFiniteMeasureOnCompacts S.area := S.area_compact_finite
    exact (S.proper.isCompact_preimage hK).measure_lt_top
  have hνfinite : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦
    (hνμ K).trans_lt (hμfinite.lt_top_of_isCompact hK)⟩
  have hνsub : (ν.comap ιA).map ιA = ν := by
    ext B hB
    rw [Measure.map_apply hMe.measurable hB,
      Measure.comap_preimage ιA ν hMe.injective hMe.measurable
        (fun s hs ↦ (hMe.measurableSet_image.2 hs).nullMeasurableSet) hB]
    rw [show range ιA = A from Subtype.range_coe]
    rw [show ν = (μHE[2] : Measure E).restrict A from rfl,
      Measure.restrict_apply (hB.inter hA), Measure.restrict_apply hB, inter_assoc,
      inter_self]
  have hAgree : ∀ᵐ y ∂μ, ∀ x z, S.position x = y → S.position z = y →
      S.tangentPlane x = S.tangentPlane z := S.ae_fiber_tangentPlane_agree
  have hνAgree := hAgree.filter_mono (ae_mono hνμ)
  have hSubAgree : ∀ᵐ y ∂ν.comap ιA, ∀ x z, S.position x = ιA y → S.position z = ιA y →
      S.tangentPlane x = S.tangentPlane z := by
    rw [← hνsub] at hνAgree
    exact ae_of_ae_map hMe.measurable.aemeasurable hνAgree
  have hPos (y : A) : 0 < θ y := by
    let : Nonempty ↥(S.position ⁻¹' {(y : E)}) := ⟨⟨σ y,hSection y⟩⟩
    let : Finite ↥(S.position ⁻¹' {(y : E)}) := (S.finite_position_fiber y).to_subtype
    exact Nat.card_pos
  refine ⟨hA,hRect,hνfinite,hθ,τ,hτ,?_,?_⟩
  · filter_upwards [hSubAgree] with y hy
    exact ⟨hPos y,S.hasApproximateSurfaceTangent_of_fiber_tangentPlane y.property (τ y)
      (fun m hm ↦ hy m (σ y) hm (hSection y))⟩
  · have hWeight : μ = ν.withDensity (fun y ↦ (θ y : ℝ≥0∞)) :=
      S.mass_eq_imageHausdorff_withDensity_fiber_card
    let f (m : M) : A := ⟨S.position m,mem_range_self _⟩
    have hf : Measurable f := by
      exact S.proper.continuous.measurable.subtype_mk
    have hMapSub : S.area.map f = μ.comap ιA := by
      ext B hB
      rw [Measure.map_apply hf hB, Measure.comap_apply ιA hMe.injective
        (fun s hs ↦ hMe.measurableSet_image.2 hs) μ hB, ← hμMap,
        Measure.map_apply S.proper.continuous.measurable (hMe.measurableSet_image.2 hB)]
      congr 1
      ext m
      constructor
      · intro hm
        exact ⟨f m,hm,rfl⟩
      · rintro ⟨y,hy,hEq⟩
        have hfy : f m = y := Subtype.ext hEq.symm
        change f m ∈ B
        rwa [hfy]
    rw [← hWeight, ← hMapSub, Measure.map_map (measurable_subtype_coe.prodMk hτ) hf]
    change S.area.map (fun x ↦ (S.position x,S.tangentPlane x)) = _
    apply Measure.map_congr
    rw [← hμMap] at hAgree
    have hMaterial := ae_of_ae_map S.proper.continuous.measurable.aemeasurable hAgree
    filter_upwards [hMaterial] with m hm
    exact Prod.ext rfl (hm m (σ (f m)) rfl (hSection (f m)))

/-- The genuine material position–plane pushforward of a proper immersed
surface is integral. -/
public theorem isIntegralSurfaceVarifold (S : ProperImmersedSurfaceSlice M E) :
    IsIntegralSurfaceVarifold S.varifold := by
  let : IsFiniteMeasureOnCompacts S.varifold := S.isFiniteMeasureOnCompacts_varifold
  obtain ⟨hA,hRect,hFinite,hθ,τ,hτ,hApprox,hJoint⟩ := S.exists_material_integral_representation
  exact ⟨inferInstance,range S.position,fun y ↦ Nat.card ↥(S.position ⁻¹' {y}),
    τ,hA,hRect,hθ,hτ,hFinite,hApprox,hJoint⟩

end ProperImmersedSurfaceSlice
end LeanGeometry.Ilmanen1995
