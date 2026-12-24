module

public import OpenGACompat.GeometricMeasureTheory.Grassmannian
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Flat tangents by blow-up

GMT-stack, Rectifiability and integration, Definition `def:approximate-tangent`.
The set convention uses unit multiplicity. For weighted measures the factor
in the limit retains the multiplicity of the tangent plane.
-/

namespace LeanGeometry.GMT

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}

/-- The rescalings of `μ` at `x` converge to `θ` times Euclidean area on `P`.
Local finiteness at `x` suffices for compactly supported tests at small scales. -/
@[expose] public def HasFlatTangentAt (μ : Measure E) (x : E) (P : OpenGA.Grassmannian E m)
    (θ : ℝ) : Prop :=
  0 < θ ∧ (∃ s ∈ 𝓝 x, μ s < ⊤) ∧
  ∀ φ : C_c(E, ℝ), Tendsto (fun r : ℝ ↦
    (r ^ m)⁻¹ * ∫ y, φ (r⁻¹ • (y - x)) ∂μ) (𝓝[>] 0)
    (𝓝 (θ * ∫ y in (P.plane : Set E), φ y ∂μHE[m]))

/-- Unit-plane blow-up of Hausdorff measure on a set. Source results specify
the measurability of the carrier separately. -/
@[expose] public def HasUnitTangentAt (M : Set E) (x : E) (P : OpenGA.Grassmannian E m) : Prop :=
  HasFlatTangentAt ((μHE[m] : Measure E).restrict M) x P 1

variable {μ : Measure E} {x : E} {P : OpenGA.Grassmannian E m} {θ c : ℝ}

/-- Multiplying a measure by a positive constant multiplies the limiting multiplicity. -/
public theorem HasFlatTangentAt.smul (h : HasFlatTangentAt μ x P θ) (hc : 0 < c) :
    HasFlatTangentAt (ENNReal.ofReal c • μ) x P (c * θ) := by
  obtain ⟨hθ, ⟨s, hs, hμ⟩, ht⟩ := h
  refine ⟨mul_pos hc hθ, ⟨s, hs, ?_⟩, fun φ ↦ ?_⟩
  · rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ
  · simp_rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul, mul_assoc c θ,
      mul_left_comm _ c]
    exact (ht φ).const_mul c

/-- Ambient Hausdorff measure on a linear plane is its intrinsic measure pushed forward
by the inclusion. -/
public theorem restrict_plane_eq_map (P : OpenGA.Grassmannian E m) :
    (μHE[m] : Measure E).restrict (P.plane : Set E) =
      (μHE[m] : Measure P.plane).map (Subtype.val : P.plane → E) := by
  have hi : Isometry (Subtype.val : P.plane → E) := isometry_subtype_coe
  rw [hi.map_euclideanHausdorffMeasure, Subtype.range_coe]

/-- Ambient plane area is the image of intrinsic volume. -/
public theorem restrict_plane_eq_map_volume (P : OpenGA.Grassmannian E m) :
    (μHE[m] : Measure E).restrict (P.plane : Set E) =
      (volume : Measure P.plane).map (Subtype.val : P.plane → E) := by
  rw [restrict_plane_eq_map]
  have hv : (μHE[m] : Measure P.plane) = volume := by
    simpa only [P.finrank_plane] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := P.plane))
  rw [hv]

private theorem plane_isAddHaarMeasure (P : OpenGA.Grassmannian E m) :
    (μHE[m] : Measure P.plane).IsAddHaarMeasure := by
  have h : (μHE[Module.finrank ℝ P.plane] : Measure P.plane).IsAddHaarMeasure := inferInstance
  rw [P.finrank_plane] at h
  exact h

/-- Every linear plane has unit-plane blow-up at each of its points. -/
public theorem hasUnitTangentAt_plane (hx : x ∈ P.plane) :
    HasUnitTangentAt (P.plane : Set E) x P := by
  let x' : P.plane := ⟨x, hx⟩
  let ν : Measure P.plane := μHE[m]
  let : ν.IsAddHaarMeasure := plane_isAddHaarMeasure P
  have hmap : (μHE[m] : Measure E).restrict (P.plane : Set E) =
      ν.map (Subtype.val : P.plane → E) := restrict_plane_eq_map P
  have he : MeasurableEmbedding (Subtype.val : P.plane → E) :=
    MeasurableEmbedding.subtype_coe P.plane.isClosed_of_finiteDimensional.measurableSet
  refine ⟨zero_lt_one, ?_, fun φ ↦ ?_⟩
  · refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
    rw [hmap, he.map_apply]
    exact measure_ball_lt_top (μ := ν) (x := x') (r := 1)
  · rw [one_mul, hmap, he.integral_map]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    rw [he.integral_map]
    change (∫ y, φ (y : E) ∂ν) = (r ^ m)⁻¹ *
      ∫ y, φ ((↑(r⁻¹ • (y - x')) : E)) ∂ν
    rw [integral_sub_right_eq_self (μ := ν) (fun z : P.plane ↦ φ (↑(r⁻¹ • z) : E)) x',
      Measure.integral_comp_inv_smul_of_nonneg ν (fun z : P.plane ↦ φ (z : E)) hr'.le,
      P.finrank_plane, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero m hr'.ne')]

/-- A nonnegative continuous compactly supported test equal to one at a point on
a plane has positive integral against the plane measure. -/
public theorem setIntegral_plane_pos {y : E} (hy : y ∈ P.plane) (f : C_c(E, ℝ))
    (hf : ∀ z, 0 ≤ f z) (hy' : f y = 1) :
    0 < ∫ z in (P.plane : Set E), f z ∂μHE[m] := by
  let : (μHE[m] : Measure P.plane).IsAddHaarMeasure := plane_isAddHaarMeasure P
  have he := P.plane.isClosed_of_finiteDimensional
  have he' : MeasurableEmbedding (Subtype.val : P.plane → E) :=
    MeasurableEmbedding.subtype_coe he.measurableSet
  rw [restrict_plane_eq_map, he'.integral_map]
  exact (f.continuous.comp continuous_subtype_val).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := (⟨y, hy⟩ : P.plane))
    (f.hasCompactSupport.comp_isClosedEmbedding he.isClosedEmbedding_subtypeVal)
    (fun z ↦ hf z) (hy'.trans_ne one_ne_zero)

variable {Q : OpenGA.Grassmannian E m}

private theorem plane_le_of_flat_tangent (h : HasFlatTangentAt μ x P θ)
    (h' : HasFlatTangentAt μ x Q c) : P.plane ≤ Q.plane := by
  intro y hy
  by_contra hQ
  obtain ⟨f, hf, hQf, hc, hn⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := y)) Q.plane.isClosed_of_finiteDimensional
    (disjoint_singleton_left.mpr hQ)
  let φ : C_c(E, ℝ) := ⟨f, hc⟩
  have hpos := setIntegral_plane_pos (P := P) hy φ (fun z ↦ (hn z).1) (hf (mem_singleton _))
  have heq := tendsto_nhds_unique (h.2.2 φ) (h'.2.2 φ)
  rw [setIntegral_eq_zero_of_forall_eq_zero (f := fun z ↦ φ z) (t := (Q.plane : Set E))
      (fun _ hz ↦ hQf hz), mul_zero] at heq
  exact (mul_pos h.1 hpos).ne' heq

/-- The full blow-up limit determines both the plane and its multiplicity. -/
public theorem HasFlatTangentAt.unique (h : HasFlatTangentAt μ x P θ)
    (h' : HasFlatTangentAt μ x Q c) : P = Q ∧ θ = c := by
  have hPQ : P = Q := OpenGA.Grassmannian.ext (le_antisymm
    (plane_le_of_flat_tangent h h') (plane_le_of_flat_tangent h' h))
  subst Q
  obtain ⟨f, hf, _, hc, hn⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (0 : E))) isClosed_empty (disjoint_empty _)
  let φ : C_c(E, ℝ) := ⟨f, hc⟩
  have hpos := setIntegral_plane_pos (P := P) P.plane.zero_mem φ
    (fun z ↦ (hn z).1) (hf (mem_singleton _))
  exact ⟨rfl, mul_right_cancel₀ hpos.ne' (tendsto_nhds_unique (h.2.2 φ) (h'.2.2 φ))⟩

end LeanGeometry.GMT
