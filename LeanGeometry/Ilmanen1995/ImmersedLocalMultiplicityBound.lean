module

public import LeanGeometry.Ilmanen1995.ImmersedSurfaceAreaMultiplicity
import Mathlib.MeasureTheory.Measure.Comap

/-! # Unweighted area near a point of a proper immersed surface -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped ENNReal Topology

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [T2Space M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Properness makes the integer number of preimages upper semicontinuous.
Each sufficiently close fiber injects into the fiber at the center. -/
public theorem exists_ball_fiber_card_le (S : ProperImmersedSurfaceSlice M E) (y : E) :
    ∃ δ > 0, ∀ z ∈ Metric.ball y δ, Nat.card ↥(S.position ⁻¹' {z}) ≤
      Nat.card ↥(S.position ⁻¹' {y}) := by
  classical
  obtain ⟨hyFin,δ,i,L,e,hδ,hPair,hSheet,hCover,hOpen⟩ :=
    S.exists_finite_local_sheets_preimage_ball y
  let P := S.position ⁻¹' {y}
  refine ⟨δ,hδ,?_⟩
  intro z hz
  let Q := S.position ⁻¹' {z}
  have hChoice (q : Q) : ∃ p : P, (q : M) ∈ (e p).source := by
    have hz' : S.position (q : M) = z := q.property
    have hPos : (q : M) ∈ S.position ⁻¹' Metric.closedBall y δ := by
      change S.position (q : M) ∈ Metric.closedBall y δ
      rw [hz']
      exact Metric.ball_subset_closedBall hz
    exact mem_iUnion.mp (hCover hPos)
  let f : Q → P := fun q ↦ Classical.choose (hChoice q)
  have hf : Injective f := by
    intro q q' h
    have hq : (q : M) ∈ (e (f q)).source := Classical.choose_spec (hChoice q)
    have hq' : (q' : M) ∈ (e (f q)).source := h.symm ▸ Classical.choose_spec (hChoice q')
    have hP := (hSheet (f q)).2.2.2.1
    have hSame : S.position (q : M) = S.position (q' : M) :=
      (show S.position (q : M) = z from q.property).trans
        (show S.position (q' : M) = z from q'.property).symm
    apply Subtype.ext
    exact congrArg (fun x : (e (f q)).source ↦ (x : M))
      (hP.injective (a₁ := ⟨q,hq⟩) (a₂ := ⟨q',hq'⟩) hSame)
  let : Finite P := hyFin.to_subtype
  exact Nat.card_le_card_of_injective f hf

variable [BorelSpace M] [SecondCountableTopology M] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The measured fibre count can be used as a weight on the closed image:
it vanishes identically outside the image. -/
public theorem mass_eq_imageHausdorff_withDensity_fiber_card
    (S : ProperImmersedSurfaceSlice M E) :
    surfaceVarifoldMass S.varifold =
      ((μHE[2] : Measure E).restrict (range S.position)).withDensity
        (fun y : E ↦ (Nat.card ↥(S.position ⁻¹' {y}) : ℝ≥0∞)) := by
  let A := range S.position
  let H : Measure E := μHE[2]
  let θ (y : E) : ℝ≥0∞ := Nat.card ↥(S.position ⁻¹' {y})
  have hθ (y : E) (hy : y ∉ A) : θ y = 0 := by
    have he : S.position ⁻¹' ({y} : Set E) = ∅ := by
      ext x; simp only [mem_preimage,mem_singleton_iff,mem_empty_iff_false,iff_false]
      exact fun h ↦ hy ⟨x,h⟩
    simp [θ,he]
  have hθI : A.indicator θ = θ := by
    funext y
    by_cases hy : y ∈ A
    · exact indicator_of_mem hy θ
    · rw [indicator_of_notMem hy, hθ y hy]
  have hLift : (H.restrict A).withDensity θ = H.withDensity (A.indicator θ) :=
    (withDensity_indicator S.proper.isClosed_range.measurableSet _).symm
  exact S.surfaceVarifoldMass_eq_withDensity_fiber_card.2.trans (by rw [hLift,hθI])

/-- The unweighted Hausdorff area of the position image is bounded above
by the actual material area measure. -/
public theorem imageHausdorff_le_mass (S : ProperImmersedSurfaceSlice M E) :
    (μHE[2] : Measure E).restrict (range S.position) ≤ surfaceVarifoldMass S.varifold := by
  rw [S.mass_eq_imageHausdorff_withDensity_fiber_card]
  let ν : Measure E := (μHE[2] : Measure E).restrict (range S.position)
  calc
    ν = ν.withDensity 1 := (withDensity_one (μ := ν)).symm
    _ ≤ _ := ?_
  apply withDensity_mono
  filter_upwards [ae_restrict_mem S.proper.isClosed_range.measurableSet] with y hy
  obtain ⟨x,hx⟩ := hy
  let : Nonempty ↥(S.position ⁻¹' {y}) := ⟨⟨x,hx⟩⟩
  let : Finite ↥(S.position ⁻¹' {y}) := (S.finite_position_fiber y).to_subtype
  change (1 : ℝ≥0∞) ≤ (Nat.card ↥(S.position ⁻¹' {y}) : ℝ≥0∞)
  exact_mod_cast (Nat.succ_le_of_lt (Nat.card_pos (α := ↥(S.position ⁻¹' {y}))))

/-- Genuine lower and upper quadratic area bounds for the unweighted
image at every image point. The lower bound uses a local bound on all
nearby fiber counts, together with the actual material density limit. -/
public theorem eventually_imageHausdorff_normalized_bounds
    (S : ProperImmersedSurfaceSlice M E) {y : E} (hy : y ∈ range S.position) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      c ≤ (((μHE[2] : Measure E).restrict (range S.position)) (Metric.ball y r)).toReal /
        (Real.pi * r^2) ∧
      (((μHE[2] : Measure E).restrict (range S.position)) (Metric.ball y r)).toReal /
        (Real.pi * r^2) ≤ C := by
  let A := range S.position
  let ν : Measure E := (μHE[2] : Measure E).restrict A
  let μ := surfaceVarifoldMass S.varifold
  let k := Nat.card ↥(S.position ⁻¹' {y})
  have hk₀ : 0 < k := by
    obtain ⟨m,hm⟩ := hy
    let : Nonempty ↥(S.position ⁻¹' {y}) := ⟨⟨m,hm⟩⟩
    let : Finite ↥(S.position ⁻¹' {y}) := (S.finite_position_fiber y).to_subtype
    exact Nat.card_pos
  have hk : 0 < (k : ℝ) := by exact_mod_cast hk₀
  obtain ⟨δ,hδ,hCard⟩ := S.exists_ball_fiber_card_le y
  have hDensity := S.tendsto_normalized_varifoldMass_ball y
  have h1 : (k : ℝ) / 2 < (k : ℝ) := half_lt_self hk
  have h2 : (k : ℝ) < (k : ℝ) + 1 := lt_add_one _
  have hμb (r : ℝ) : μ (Metric.ball y r) ≠ ⊤ := by
    rw [show μ = surfaceVarifoldMass S.varifold from rfl, S.surfaceVarifoldMass_eq,
      Measure.map_apply S.proper.continuous.measurable Metric.isOpen_ball.measurableSet]
    let : IsFiniteMeasureOnCompacts S.area := S.area_compact_finite
    exact ne_of_lt ((measure_mono (preimage_mono Metric.ball_subset_closedBall)).trans_lt
      (S.proper.isCompact_preimage (isCompact_closedBall y r)).measure_lt_top)
  refine ⟨1/2,(k : ℝ)+1,by norm_num,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ, hDensity.eventually (Ioo_mem_nhds h1 h2)] with r hr hMass
  have hBall := Metric.ball_subset_ball (x := y) hr.2.le
  let B := Metric.ball y r
  have hνle : ν B ≤ μ B := S.imageHausdorff_le_mass B
  have hνb : ν B ≠ ⊤ := ne_top_of_le_ne_top (hμb r) hνle
  have hUpper : μ B ≤ (k : ℝ≥0∞) * ν B := by
    rw [show μ = surfaceVarifoldMass S.varifold from rfl,
      S.mass_eq_imageHausdorff_withDensity_fiber_card, withDensity_apply _ Metric.isOpen_ball.measurableSet]
    calc
      _ ≤ ∫⁻ _ in B, ↑k ∂ν := setLIntegral_mono' Metric.isOpen_ball.measurableSet
        (fun z hz ↦ by exact_mod_cast hCard z (hBall hz))
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hUpperReal : (μ B).toReal ≤ (k : ℝ) * (ν B).toReal := by
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) hνb) hUpper).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast])
  have hDen : 0 < Real.pi * r^2 := mul_pos Real.pi_pos (sq_pos_of_pos hr.1)
  have hMass' : (k : ℝ)/2 < (μ B).toReal / (Real.pi * r^2) ∧
      (μ B).toReal / (Real.pi * r^2) < (k : ℝ)+1 := hMass
  have hBound := div_le_div_of_nonneg_right hUpperReal hDen.le
  change 1/2 ≤ (ν B).toReal / (Real.pi * r^2) ∧
    (ν B).toReal / (Real.pi * r^2) ≤ (k : ℝ)+1
  constructor
  · rw [mul_div_assoc] at hBound
    by_contra! h
    have hn := mul_lt_mul_of_pos_left h hk
    linarith [hMass'.1, hBound]
  · exact (div_le_div_of_nonneg_right (ENNReal.toReal_mono (hμb r) hνle) hDen.le).trans hMass'.2.le

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
